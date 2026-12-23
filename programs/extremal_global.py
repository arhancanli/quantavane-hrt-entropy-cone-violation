"""Program T.  Areas of extremal spacelike surfaces in AdS4 near a totally geodesic half-plane.  Null coordinates over H^2, spectral method, no cutoff.

The surface is a graph over the hyperbolic plane H^2 with polar coordinates (chi, th), c = cos(chi) in (0, 1], metric (dchi^2 + sin^2(chi) dth^2)/c^2,
area element dc dth/c^2.  In the half-plane model u = z a, v = z b.  With n = grad ln z and P = grad a + a n, Q = grad b + b n (these are grad u, grad v)
the area density is sqrt(1 - P.Q - (P x Q)^2/4).
Solution to lowest order, for boundary data f = sum f_m e^{i m th}:   a = sum f_m rho^|m| (1 + |m| c)/c e^{i m th},   rho^2 = (1 - c)/(1 + c).
The quadratic part of the area is removed exactly.  It is the convergent sum  pi sum |m| (m^2 - 1) fu_m conj(fv_m), so
    area = -2 pi + pi sum |m|(m^2-1) fu_m conj(fv_m) - K(al, be)/2 + int (density - 1 - its quadratic part),   K(al, be) = int (grad al.grad be + 2 al be),
where al, be are the corrections to the lowest-order solution.  If fu fv = 0 at every boundary point nothing diverges.  If fu fv is not zero (eta > 0) the
local term sqrt(1 - fu' fv') - 1 + fu' fv'/2 is subtracted; its integral with 1/c^2 has the finite part - int dth.

Curves: the line u = v = 0 with four bumps.  Bit 1 for B (C): the bump of B (C) is present, that is, B (C) is NOT in the region.  Bit 1 for A (D): A (D) is
in the region.  The bumps b, c are (u, v) = h p (-1, eta), the bumps a, d are h p (eta, -1).

Use:  extremal_global.py controls | orders | table [quick]
"""
import json, sys, time
import numpy as np
rfft, irfft = np.fft.rfft, np.fft.irfft

# regions with E, code = bits of B, C, A, D as explained above; value = sign in Q_E
REGIONS = {"0110": ("ABE", 1), "1010": ("ACE", 1), "1111": ("ADE", 1), "0101": ("BDE", 1), "1001": ("CDE", 1),
           "0111": ("ABDE", -1), "1011": ("ACDE", -1), "0000": ("BCE", -1), "1110": ("AE", -1), "1101": ("DE", -1)}


class Solver:
    """N points in th, Nc Gauss points in c, corrections with M Fourier modes and K polynomials, which start with c^power at the boundary:
    power 2 if fu fv = 0, power 1 if not"""

    def __init__(self, N, Nc, M, K, power=2):
        self.N, self.M = N, M
        x, wx = np.polynomial.legendre.leggauss(Nc)
        self.c = c = (x + 1) / 2
        self.sin = sin = np.sqrt((1 - c) * (1 + c))
        self.weight = wx / 2 / c ** 2
        self.th = 2 * np.pi * np.arange(N) / N
        self.m = m = np.arange(N // 2 + 1)
        C, S = c[:, None], sin[:, None]
        radial = np.exp(np.maximum(m * 0.5 * np.log((1 - C) / (1 + C)), -700))              # rho^m
        self.lift0 = radial * (1 + m * C) / C
        slope = radial * (m / C - (1 + m * C) / C ** 2 - m * (1 + m * C) / C / S ** 2)       # derivative in c
        self.lift1 = -C * S * slope                                                          # unit derivative in chi
        # orthonormal basis for the corrections, one for every Fourier mode
        P = np.polynomial.legendre.legvander(2 * c - 1, K - 1)
        dP = np.stack([2 * np.polynomial.legendre.legval(2 * c - 1, np.polynomial.legendre.legder(e)) if i else 0 * c for i, e in enumerate(np.eye(K))], 1)
        self.B = np.zeros((M + 1, Nc, K)); self.B1 = self.B.copy()
        q = np.sqrt(self.weight)[:, None]
        for j in range(M + 1):
            r = radial[:, j][:, None]
            e = C ** power * r * P
            e1 = -C * S * r * (power * C ** (power - 1) * P + C ** power * dP) + C * j / S * e
            _, sv, Vt = np.linalg.svd(np.vstack([q * e1, q * C * j / S * e, np.sqrt(2) * q * e]), full_matrices=False)
            T = np.where(sv > 1e-10 * sv[0], 1 / np.maximum(sv, 1e-300), 0) * Vt.T
            self.B[j], self.B1[j] = e @ T, e1 @ T
        # n = grad ln z in the frame (chi, th)
        ct, st = np.cos(self.th), np.sin(self.th)
        den = 1 + S * ct
        self.n1, self.n2 = -S - C ** 2 * ct / den, C * st / den
        self.edge, self.st = 1 + ct, st

    def lift(self, f):
        """lowest-order solution for the boundary data f: value and two derivatives"""
        F = rfft(f); G = 1j * self.m * F; G[-1] = 0
        return np.stack([irfft(F * self.lift0, self.N, 1), irfft(F * self.lift1, self.N, 1), irfft(G * self.lift0, self.N, 1) * (self.c / self.sin)[:, None]])

    def synthesis(self, al):
        g, g1 = np.einsum("mik,mk->im", self.B, al), np.einsum("mik,mk->im", self.B1, al)
        full = lambda q: irfft(q * self.N, self.N, 1)
        return np.stack([full(g), full(g1), full(1j * np.arange(self.M + 1) * g) * (self.c / self.sin)[:, None]])

    def projection(self, g0, g1, g2):
        four = lambda g: rfft(g, axis=1)[:, :self.M + 1] / self.N * self.weight[:, None]
        r = 2 * (np.einsum("mik,im->mk", self.B, four(g0)) + np.einsum("mik,im->mk", self.B1, four(g1))
                 - 1j * np.arange(self.M + 1)[:, None] * np.einsum("mik,im->mk", self.B, four(g2) * (self.c / self.sin)[:, None]))
        r[0] = r[0].real
        return r

    def form(self, x, y):
        t = (x * y.conj()).real.sum(1)
        return 2 * np.pi * (t[0] + 2 * t[1:].sum())

    def integral(self, g):
        return 2 * np.pi / self.N * (self.weight @ g).sum()

    def quadratic(self, fu, fv):
        t = (rfft(fu) * rfft(fv).conj()).real / self.N ** 2 * self.m * (self.m ** 2 - 1.0)
        return 2 * np.pi * t[1:].sum()

    def gradients(self, a):
        return a[1] + a[0] * self.n1, a[2] + a[0] * self.n2

    def density(self, a, b):
        """density minus 1 minus its quadratic part, and its derivatives with respect to a, b and their gradients"""
        P1, P2 = self.gradients(a); Q1, Q2 = self.gradients(b); self.PQ = P1, P2, Q1, Q2
        p, k = P1 * Q1 + P2 * Q2, P1 * Q2 - P2 * Q1
        D = 1 - p - k * k / 4; L = np.sqrt(D); self.least = D.min()
        l1 = (D - 1) / (L + 1)
        g = (-k * k / 4 + p / 2 * l1) / (L + 1)
        ga = (Q1 * l1 - k / 2 * Q2) / (2 * L), (Q2 * l1 + k / 2 * Q1) / (2 * L)
        gb = (P1 * l1 + k / 2 * P2) / (2 * L), (P2 * l1 - k / 2 * P1) / (2 * L)
        full = lambda w: (w[0] * self.n1 + w[1] * self.n2,) + w
        return g, full(ga), full(gb)

    def area(self, fu, fv, lifts=None, tol=1e-9, maxit=40):
        """area of the extremal surface, by fixed-point iteration with Anderson acceleration"""
        a1, b1 = lifts if lifts else (self.lift(fu), self.lift(fv))
        al = np.zeros((self.M + 1, self.B.shape[2]), complex); be = al.copy(); X, F = [], []
        d = lambda f: irfft(1j * self.m * rfft(f) * (self.m < self.N // 2), self.N)
        d_line = lambda f: d(f) + f * self.st / np.where(self.edge < 1e-12, 1, self.edge)     # derivative along the straight line
        q = d_line(fu) * d_line(fv)
        local = np.sqrt(1 - q) - 1 + q / 2
        for it in range(maxit):
            g, ga, gb = self.density(a1 + self.synthesis(al), b1 + self.synthesis(be))
            f = np.stack([self.projection(*gb) - al, self.projection(*ga) - be])
            res = np.sqrt((abs(f) ** 2).sum())
            if res < tol:
                break
            X, F = (X + [np.stack([al, be])])[-6:], (F + [f])[-6:]
            v = X[-1] + f
            if len(X) > 1:
                real = lambda z: np.concatenate([z.real.ravel(), z.imag.ravel()])
                dF = [F[i + 1] - F[i] for i in range(len(F) - 1)]
                g_ = np.linalg.lstsq(np.stack([real(z) for z in dF], 1), real(f), rcond=1e-12)[0]
                for i, gi in enumerate(g_):
                    v = v - gi * (X[i + 1] - X[i] + dF[i])
            al, be = v
        self.residual = res
        return -2 * np.pi + self.quadratic(fu, fv) - self.form(al, be) / 2 + self.integral(g - local) - 2 * np.pi / self.N * np.sum(local)

    def slope(self):
        """largest |grad T| of the last surface, least value over the boosts u -> lam u, v -> v/lam.  The slice t = T is spacelike if it is below 1"""
        P1, P2, Q1, Q2 = self.PQ
        a, b, c = P1 ** 2 + P2 ** 2, Q1 ** 2 + Q2 ** 2, 2 * (P1 * Q1 + P2 * Q2)
        return min(np.sqrt((l * l * a + b / l ** 2 + c).max()) / 2 for l in np.exp(np.linspace(-0.6, 0.6, 13)))

    def orders(self, a, b):
        """terms of order 4 and 6 in the displacement at eta = 0"""
        P, Q = self.gradients(a), self.gradients(b)
        P2, Q2, p = P[0] ** 2 + P[1] ** 2, Q[0] ** 2 + Q[1] ** 2, P[0] * Q[0] + P[1] * Q[1]
        source = lambda V, W: self.projection(-(V[0] * self.n1 + V[1] * self.n2) * W / 4, -V[0] * W / 4, -V[1] * W / 4)
        return self.integral(-P2 * Q2 / 8), self.integral(-p * P2 * Q2 / 16) + self.form(source(P, Q2), source(Q, P2)) / 2


def bumps(s, name):
    """boundary data of the bumps b, c, a, d of the layouts of layouts.json"""
    lay = json.load(open("layouts.json"))[name]
    profile = lambda x: np.where(abs(x) < 1, (1 - np.minimum(x * x, 1)) ** 4, 0)
    out = []
    for key in ("p1", "p2", "q1", "q2"):
        y0, w = lay[key]
        if lay.get("circle"):
            out.append(profile(((s.th - np.radians(y0) + np.pi) % (2 * np.pi) - np.pi) / np.radians(w)))
        else:                                   # bump in y = L tan(th/2); the boost makes the numbers of equal size
            y = lay["L"] * np.tan(np.where(s.edge < 1e-12, 0, s.th) / 2)
            out.append((lay["boost"] if key[0] == "p" else 1 / lay["boost"]) * profile((y - y0) / w) * s.edge / lay["L"])
    return out


def combination(s, name, h, eta, areas=None):
    f = bumps(s, name); L = [s.lift(q) for q in f]
    mix = lambda co, fields: sum(c * q for c, q in zip(co, fields))
    total, slope = 0, 0
    for code, (region, sign) in REGIONS.items():
        b = [int(q) for q in code]
        cu = [-h * b[0], -h * b[1], eta * h * b[2], eta * h * b[3]]; cv = [eta * h * b[0], eta * h * b[1], -h * b[2], -h * b[3]]
        A = s.area(mix(cu, f), mix(cv, f), (mix(cu, L), mix(cv, L)))
        if not (s.least > 0 and s.residual < 1e-8):
            raise ArithmeticError("no convergence for " + region)
        total += sign * A; slope = max(slope, s.slope())
        if areas is not None: areas[region] = A
    return total, slope


def coefficients(s, name):
    f = bumps(s, name); L = [s.lift(q) for q in f]
    m4 = m6 = 0
    for code, (_, sign) in REGIONS.items():
        b = [int(q) for q in code]
        if any(b):
            o = s.orders(-b[0] * L[0] - b[1] * L[1], -b[2] * L[2] - b[3] * L[3]); m4 += sign * o[0]; m6 += sign * o[1]
    return m4, m6, 2 * (s.quadratic(f[0], f[1]) + s.quadratic(f[2], f[3]))


if __name__ == "__main__":
    mode, ok, t0 = sys.argv[1], True, time.time()
    if mode == "controls":
        # a cut of the null plane u = al y - al^2 v/4 with any v(y) has the area of the straight line, although both displacements are large
        for grid in ((256, 48, 48, 12, 1), (512, 64, 64, 14, 1)):
            s = Solver(*grid); f = bumps(s, "square")
            for al, h in ((0.5, 0.2), (0.8, 0.3)):
                fv = h * (f[0] - 0.7 * f[1] + 0.5 * f[2]); fu = al * np.sin(s.th) - al ** 2 / 4 * fv
                d = s.area(fu, fv) + 2 * np.pi
                print("CONTROL cut of a null plane, alpha %.1f, h %.1f, grid %s: quadratic part %+.4e, area + 2 pi = %+.1e" % (al, h, grid, s.quadratic(fu, fv), d), flush=True)
        ok &= abs(d) < 1e-9
        q, _ = combination(s, "nested", 0.3, 0.0)
        print("CONTROL layout nested, h 0.3, eta 0: 4G Q_E = %+.6e, no violation expected" % q); ok &= q > 3e-6
    elif mode == "orders":
        for name, grid, c4 in (("square", (512, 64, 32, 12), 8.840248e-5), ("near", (1024, 72, 72, 12), 1.685024e-5), ("nested", (512, 64, 32, 12), -3.915847e-4)):
            m4, m6, c2 = coefficients(Solver(*grid), name)
            print("ORDERS %s: h^4 coefficient %.8e (coefficient.py: %.6e), h^6 coefficient %.6e%s" % (name, m4, -c4, m6, ", eta h^2 coefficient c2 = %.6f" % c2 if name != "near" else ""), flush=True)
            ok &= abs(m4 + c4) < 2e-6 * abs(c4)
    else:
        rows = [("square", 0.15, 0), ("square", 0.3, 0), ("square", 0.45, 0), ("nested", 0.3, 0), ("square", 0.3, 1e-5), ("square", 0.3, 2e-5), ("square", 0.3, 2e-4)]
        known = dict(zip(rows, (-4.17750e-8, -5.31181e-7, -1.62017e-6, 3.178884e-6, -4.587124e-7, -3.86244e-7, 9.18176e-7)))
        grids = (((256, 40, 24, 10), (256, 40, 32, 12)),) + (() if "quick" in sys.argv else (((512, 64, 40, 12), (512, 64, 40, 12)),))
        for g0, g1 in grids:
            solvers = Solver(*g0, 2), Solver(*g1, 1)
            for name, h, eta in rows:
                q, slope = combination(solvers[eta > 0], name, h, eta)
                print("Q T %s h %.2f eta %.0e grid %d: 4G Q_E = %+.7e  slope %.3f" % (name, h, eta, g0[0], q, slope), flush=True)
                ok &= abs(q - known[name, h, eta]) < 3e-12 and slope < 1
        if "quick" not in sys.argv:
            q, slope = combination(Solver(1024, 72, 72, 12), "near", 0.2, 0.0)
            print("Q T near h 0.20 eta 0 grid 1024: 4G Q_E = %+.7e  slope %.3f" % (q, slope)); ok &= abs(q + 2.66522e-8) < 1e-12
    print("time %.1f s" % (time.time() - t0)); print("RESULT ALL CHECKS PASSED" if ok else "FAILED")
    sys.exit(0 if ok else 1)
