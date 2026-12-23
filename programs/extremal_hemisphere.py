"""Program S.  Areas of extremal spacelike surfaces in AdS4 anchored on closed curves near the unit circle.  Spectral method.

Coordinates: x-plane polar radius r = e^s sin(chi), z = e^s cos(chi), t = e^s tau.  Unknown functions s(chi,th), tau(chi,th).
Induced metric = [ round metric + ds ds - (dtau + tau ds)(dtau + tau ds) ] / cos^2 chi.  With p = grad s, q = grad tau + tau grad s:
    area = int dc dth c^-2 sqrt(D),   D = 1 + |p|^2 - |q|^2 - (p x q)^2,   c = cos chi.
Boundary data s0(th), tau0(th); D0 = D at c = 0.  Cutoff z = eps:  area = Length/eps + A + O(eps),
    A = int dth int_0^1 dc c^-2 (sqrt D - sqrt D0) - int dth sqrt D0.          (unit circle: A = -2 pi)
Fields = first-order solution sum_m f_m rho^|m| (1+|m| c) e^{im th} (exact lift of the boundary data) + c^2 rho^|m| (polynomial in c) e^{im th}.
Stationary point by iteration with the exact inverse of the second variation at the unit hemisphere, with Anderson acceleration.
A is stationary, so an error e of the fields changes A by O(e^2).

Curves: straight line x = t = 0 with bumps, u = t-x, v = t+x, carried to the unit circle by the inversion about (0,-1/2,0) (exactly, no expansion).
    u = -h (sum of chosen p-bumps) + eta h (sum of chosen q-bumps),   v = -h (sum of chosen q-bumps) + eta h (sum of chosen p-bumps).
The code of a curve has four bits for the bumps p1 p2 q1 q2 (1 = present).  p1, p2 are the bumps b, c of the paper (present = B, C not in the region),
q1, q2 the bumps a, d (present = A, D in the region).
A line of output:  AREA S layout h eta curve grid value length residual steps least-D time

Use:  extremal_hemisphere.py controls g1,g2        extremal_hemisphere.py areas square 0.3 0,0.00002 g1,g2,g3 [curves]
The files in output/ were made with this program; the grids g3, g4 take minutes.
"""
import json, sys, time
import numpy as np

def bump(s, kind):
    ins = np.abs(s) < 1
    s2 = np.where(ins, s * s, 0.0)
    if kind == "exp":
        val = np.exp(1 - 1 / (1 - s2))
    elif kind == "exp0":
        val = np.exp(-1 / (1 - s2))
    else:
        val = (1 - s2) ** int(kind)
    return np.where(ins, val, 0.0)

class Solver:
    def __init__(self, N, Nc, M, K):
        self.N, self.Nc, self.M, self.K = N, Nc, M, K
        x, w = np.polynomial.legendre.leggauss(Nc)
        c = 0.5 * (x + 1); self.c = c; self.w = 0.5 * w
        sn = np.sqrt((1 - c) * (1 + c)); self.sn = sn
        rho = np.sqrt((1 - c) / (1 + c))
        m = np.arange(N // 2 + 1); self.m = m
        with np.errstate(under="ignore"):
            rm = rho[:, None] ** m[None, :]
        self.E = rm * (1 + m * c[:, None])
        self.Ex = m * rm * (1 + m * c[:, None]) / sn[:, None] - m * rm * sn[:, None]
        self.W = self.w / c ** 2
        # orthonormal basis of the corrections for every mode m <= M
        P = np.polynomial.legendre.legvander(2 * c - 1, K - 1)
        dP = np.stack([np.polynomial.legendre.legval(2 * c - 1, np.polynomial.legendre.legder(np.eye(K)[k])) * 2 if k else 0 * c for k in range(K)], 1)
        self.B = np.zeros((M + 1, Nc, K)); self.Bx = np.zeros((M + 1, Nc, K))
        sq = np.sqrt(self.W)
        for j in range(M + 1):
            r = rm[:, j][:, None]
            e = c[:, None] ** 2 * r * P
            ex = -sn[:, None] * r * (2 * c[:, None] * P + c[:, None] ** 2 * dP) + j * e / sn[:, None]
            G = np.vstack([sq[:, None] * ex, sq[:, None] * j * e / sn[:, None]])
            _, sv, Vt = np.linalg.svd(G, full_matrices=False)
            keep = sv > 1e-9 * sv[0]
            T = np.where(keep, 1 / np.where(keep, sv, 1), 0)[None, :] * Vt.T
            self.B[j] = e @ T; self.Bx[j] = ex @ T

    def lift(self, f):
        F = np.fft.rfft(f); Fd = 1j * self.m * F; Fd[-1] = 0
        n = self.N
        return [np.fft.irfft(F * self.E, n, axis=1), np.fft.irfft(F * self.Ex, n, axis=1),
                np.fft.irfft(Fd * self.E, n, axis=1) / self.sn[:, None], np.fft.irfft(Fd, n)]

    def synth(self, a):
        n, M = self.N, self.M
        f = np.einsum("mik,mk->im", self.B, a); fx = np.einsum("mik,mk->im", self.Bx, a)
        full = lambda g: np.fft.irfft(np.pad(g, ((0, 0), (0, n // 2 - M))) * n, n, axis=1)
        return full(f), full(fx), full(1j * np.arange(M + 1) * f) / self.sn[:, None]

    def project(self, G1, G2, G0=None):
        n, M = self.N, self.M
        four = lambda g: np.fft.rfft(g, axis=1)[:, :M + 1] / n * self.W[:, None]
        r = np.einsum("mik,im->mk", self.Bx, four(G1)) - 1j * np.arange(M + 1)[:, None] * np.einsum("mik,im->mk", self.B, four(G2) / self.sn[:, None])
        if G0 is not None:
            r = r + np.einsum("mik,im->mk", self.B, four(G0))
        r[0] = r[0].real
        return r

    def evaluate(self, a, b):
        s = self.synth(a); u = self.synth(b)
        p1, p2 = self.S[1] + s[1], self.S[2] + s[2]
        tau = self.T[0] + u[0]
        q1, q2 = self.T[1] + u[1] + tau * p1, self.T[2] + u[2] + tau * p2
        k = p1 * q2 - p2 * q1
        D = 1 + p1 * p1 + p2 * p2 - q1 * q1 - q2 * q2 - k * k
        if not D.min() > 0:
            raise ArithmeticError("surface not spacelike")
        R = np.sqrt(D)
        A = 2 * np.pi / self.N * (np.sum(self.W[:, None] * (D - self.D0) / (R + self.R0)) - np.sum(self.R0))
        a1, a2 = (p1 - k * q2) / R, (p2 + k * q1) / R
        b1, b2 = (-q1 + k * p2) / R, (-q2 - k * p1) / R
        rs = self.project(a1 + tau * b1, a2 + tau * b2)
        rt = self.project(b1, b2, b1 * p1 + b2 * p2)
        self.margin = D.min()
        return A, rs, rt

    def solve(self, s0, t0, tol=1e-11, maxit=200):
        self.S = self.lift(s0); self.T = self.lift(t0)
        ds, dt = self.S[3], self.T[3] + t0 * self.S[3]
        self.D0 = 1 + ds ** 2 - dt ** 2; self.R0 = np.sqrt(self.D0)
        length = 2 * np.pi / self.N * np.sum(np.exp(s0) * self.R0)
        sh = (self.M + 1, self.K); n = sh[0] * sh[1]
        pack = lambda a, b: np.concatenate([a.real.ravel(), a.imag.ravel(), b.real.ravel(), b.imag.ravel()])
        unpack = lambda v: ((v[:n] + 1j * v[n:2 * n]).reshape(sh), (v[2 * n:3 * n] + 1j * v[3 * n:]).reshape(sh))
        v = np.zeros(4 * n); X, Fs = [], []
        for it in range(maxit):
            A, rs, rt = self.evaluate(*unpack(v))
            f = pack(-rs, rt); res = np.sqrt(np.sum(f * f))
            if res < tol:
                break
            X.append(v); Fs.append(f)
            if len(X) > 8:
                X.pop(0); Fs.pop(0)
            if len(X) == 1:
                v = v + f
            else:
                dF = np.stack([Fs[i + 1] - Fs[i] for i in range(len(Fs) - 1)], 1)
                dX = np.stack([X[i + 1] - X[i] for i in range(len(X) - 1)], 1)
                g = np.linalg.lstsq(dF, f, rcond=1e-12)[0]
                v = v + f - (dX + dF) @ g
        self.sol = unpack(v)
        return A, length, res, it

def bumped_circle(lay, subset, h, eta, N):
    """boundary data (s0, tau0) on the uniform grid in th; subset = four bits for p1 p2 q1 q2 (1 = bump present)"""
    kind = str(lay["kind"])
    def displacement(th):
        half = 0.5 * th
        vals = []
        for name in ("p1", "p2", "q1", "q2"):
            y0, w = lay[name]
            if lay.get("circle"):
                d = (th - np.radians(y0) + np.pi) % (2 * np.pi) - np.pi
                vals.append(h * bump(d / np.radians(w), kind))
            else:                       # bump in y = L tan(th/2); divide by dy/dth
                y = lay["L"] * np.tan(half)
                vals.append(h * bump((y - y0) / w, kind) * 2 * np.cos(half) ** 2 / lay["L"])
        p = lay.get("hp", 1.0) * (subset[0] * vals[0] + subset[1] * vals[1]); q = lay.get("hq", 1.0) * (subset[2] * vals[2] + subset[3] * vals[3])
        lam = lay.get("boost", 1.0)           # boost u -> lam u, v -> v/lam: same areas, better balanced numbers
        return lam * (-p + eta * q), (-q + eta * p) / lam
    grid = 2 * np.pi * (np.arange(N) + 0.5) / N
    def image(th):
        u, v = displacement(th)
        t, x = 0.5 * (u + v), 0.5 * (v - u)
        k = 1 + x - u * v / (4 * np.cos(0.5 * th) ** 2)
        X, Y, T = (1 + np.cos(th) + x) / k - 1, np.sin(th) / k, t / k
        return X, Y, T
    th = grid.copy()
    for _ in range(200):
        X, Y, T = image(th)
        d = (grid - np.arctan2(Y, X) + np.pi) % (2 * np.pi) - np.pi
        th = th + d
        if np.abs(d).max() < 1e-15:
            break
    X, Y, T = image(th)
    R = np.hypot(X, Y)
    return np.log(R), T / R

def curve_from_points(fun, N):
    """fun(phi) -> (t, x, y): resample at uniform polar angle"""
    grid = 2 * np.pi * (np.arange(N) + 0.5) / N; ph = grid.copy()
    for _ in range(500):
        t, x, y = fun(ph)
        d = (grid - np.arctan2(y, x) + np.pi) % (2 * np.pi) - np.pi
        ph = ph + d
        if np.abs(d).max() < 3e-16:
            break
    t, x, y = fun(ph); R = np.hypot(x, y)
    return np.log(R), t / R

GRIDS = {"g0": (128, 24, 12, 6), "g1": (512, 48, 24, 8), "g2": (1024, 72, 48, 12), "g3": (2048, 108, 96, 16), "g4": (4096, 160, 160, 20)}

def controls(grids):
    ok = True
    def boosted(ph, b=0.35, a=1.1, t0=0.05, cx=0.12, cy=-0.07):
        g = 1 / np.sqrt(1 - b * b)
        return t0 + g * b * a * np.cos(ph), cx + g * a * np.cos(ph), cy + a * np.sin(ph)
    def cone(ph):
        g = 1 + 0.18 * np.cos(2 * ph + 0.3) + 0.1 * np.sin(3 * ph)
        return -1 + g + 0.05, 0.1 + g * np.cos(ph), -0.05 + g * np.sin(ph)
    def static(ph):
        return 0 * ph + 0.1, 0.15 + 1.2 * np.cos(ph), 0.1 + 1.2 * np.sin(ph)
    for name, f in (("shifted circle", static), ("boosted shifted circle", boosted), ("wavy cut of a light cone", cone)):
        last = None
        for g in grids:
            sol = Solver(*GRIDS[g]); A, L, res, it = sol.solve(*curve_from_points(f, sol.N))
            last = abs(A + 2 * np.pi)
            size = np.sqrt(sum(np.sum(abs(z) ** 2) for z in sol.sol))
            print(f"CONTROL S {name} {g}: A + 2 pi = {A + 2*np.pi:+.3e}, residual {res:.1e}, steps {it}, size of the correction {size:.2e}", flush=True)
        good = last < 1e-7; ok &= good
        print(f"CONTROL S {name}: {'PASS' if good else 'FAIL'}", flush=True)
    return ok

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "controls":
        ok = controls(sys.argv[2].split(",")); print("RESULT ALL CHECKS PASSED" if ok else "FAILED"); sys.exit(0 if ok else 1)
    lays = json.load(open("layouts.json")); name, hs, etas, grids = sys.argv[2:6]
    subsets = [tuple(int(ch) for ch in q) for q in sys.argv[6].split(",")] if len(sys.argv) > 6 else [tuple((n >> (3 - i)) & 1 for i in range(4)) for n in range(16)]
    ok = True
    for g in grids.split(","):
        sol = Solver(*GRIDS[g])
        for h in map(float, hs.split(",")):
            for eta in map(float, etas.split(",")):
                for sub in subsets:
                    t = time.time()
                    try:
                        A, L, res, it = sol.solve(*bumped_circle(lays[name], sub, h, eta, sol.N))
                        print(f"AREA S {name} {h} {eta} {''.join(map(str, sub))} {g} {A:.17e} {L:.17e} {res:.1e} {it} {sol.margin:.3f} {time.time()-t:.1f}s", flush=True); ok &= res < 1e-9
                    except ArithmeticError as e:
                        print(f"AREA S {name} {h} {eta} {''.join(map(str, sub))} {g} nan nan nan 0 0 {e}", flush=True); ok = False
    print("RESULT ALL CHECKS PASSED" if ok else "FAILED: an iteration did not converge")
