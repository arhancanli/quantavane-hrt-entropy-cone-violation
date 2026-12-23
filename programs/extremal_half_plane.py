"""Program F.  Areas of extremal spacelike surfaces in AdS4 over a half-plane.  Finite elements, no first-order lift.

Surface u = U(y,z), v = V(y,z) in ds^2 = (dz^2 + dy^2 - du dv)/z^2, area density z^-2 sqrt(1 - grad U.grad V - {U,V}^2/4).
With y + i z = L e^{sg + i th} and U = L e^{sg} S_u, V = L e^{sg} S_v the area minus the area of the flat half-plane is
    int dsg dth sin^-2 th (sqrt D - 1),  D = 1 - P.Q - (P x Q)^2/4,  P = (d_sg S_u + S_u, d_th S_u),  Q the same for S_v.
Fields S = f_0(sg) (1+cos th)/2 + f_pi(sg) (1-cos th)/2 + sin^2 th psi(sg,th); f_0, f_pi are the boundary data at y > 0 and y < 0.
psi: quadratic elements on a smoothly graded grid.  Divergent part (cutoff z = eps): the local density g = sqrt(1 - p) - 1, p = u0' v0', times 1/eps.  It is removed with
g (1+cos th)/2 sin^-2 th, whose integral with the same cutoff is exactly g r/eps + O(eps), so nothing finite is removed.
Stationary point: Newton iteration with a sparse direct solver.  Same curves and same line format as program S (extremal_hemisphere.py); here the
straight line has area 0 (there it has -2 pi).  No code is shared with program S or T, only layouts.json.

Use:  extremal_half_plane.py controls 4,8,16        extremal_half_plane.py areas square 0.3 0,0.00002 f0,f1,f2 [curves]
The files in output/ were made with this program; the grid f3 takes minutes.
"""
import json, sys, time
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla

def bump(s, kind):
    ins = np.abs(np.real(s)) < 1
    s2 = np.where(ins, s * s, 0.0)
    if kind == "exp":
        val = np.exp(1 - 1 / (1 - s2))
    elif kind == "exp0":
        val = np.exp(-1 / (1 - s2))
    else:
        val = (1 - s2) ** int(kind)
    return np.where(ins, val, 0.0)

class Fem:
    def __init__(self, bs, bt, periodic=False):
        """bs, bt: break points of the elements in sg and th"""
        ns, nt = len(bs) - 1, len(bt) - 1; self.ns, self.nt = ns, nt
        x, w = np.polynomial.legendre.leggauss(4); x = 0.5 * (x + 1); w = 0.5 * w
        N = np.stack([(1 - x) * (1 - 2 * x), 4 * x * (1 - x), x * (2 * x - 1)]); dN = np.stack([4 * x - 3, 4 - 8 * x, 4 * x - 1])
        hs, ht = np.diff(bs), np.diff(bt)
        es = bs[:-1, None] + hs[:, None] * x; et = bt[:-1, None] + ht[:, None] * x
        hs = np.repeat(hs, nt)[:, None, None]; ht = np.tile(ht, ns)[:, None, None]
        # element (i,j), Gauss point (a,b), node (k,l)
        self.sg = np.broadcast_to(es[:, None, :, None], (ns, nt, 4, 4)).reshape(ns * nt, 16)
        self.th = np.broadcast_to(et[None, :, None, :], (ns, nt, 4, 4)).reshape(ns * nt, 16)
        NN = np.einsum("ka,lb->abkl", N, N).reshape(1, 16, 9); Ns = np.einsum("ka,lb->abkl", dN, N).reshape(1, 16, 9) / hs
        Nt = np.einsum("ka,lb->abkl", N, dN).reshape(1, 16, 9) / ht
        sn, cs = np.sin(self.th)[..., None], np.cos(self.th)[..., None]
        self.b1 = sn ** 2 * (Ns + NN); self.b2 = 2 * sn * cs * NN + sn ** 2 * Nt
        self.W = np.einsum("a,b->ab", w, w).reshape(16)[None, :] * hs[:, :, 0] * ht[:, :, 0] / np.sin(self.th) ** 2
        ms = 2 * ns if periodic else 2 * ns + 1; mt = 2 * nt + 1
        i = 2 * np.arange(ns)[:, None] + np.arange(3); j = 2 * np.arange(nt)[:, None] + np.arange(3)
        self.dof = (((i % ms)[:, None, :, None]) * mt + j[None, :, None, :]).reshape(ns * nt, 9)
        self.n = ms * mt
        ed = np.concatenate([self.dof, self.dof + self.n], 1)
        self.ed = ed; self.I = np.repeat(ed, 18, axis=1).ravel(); self.J = np.tile(ed, (1, 18)).ravel()

    def data(self, f0, fp):
        """f0, fp: functions of sg (analytic, derivative by complex step)"""
        e = 1e-30; c = np.cos(self.th); s = np.sin(self.th)
        a, b = f0(self.sg + 1j * e), fp(self.sg + 1j * e)
        a, da, b, db = a.real, a.imag / e, b.real, b.imag / e
        return (0.5 * ((a + da) * (1 + c) + (b + db) * (1 - c)), 0.5 * s * (b - a), a + da, b + db)

    def solve(self, u, v, tol=1e-11, maxit=16):
        Pu, Pv = self.data(*u), self.data(*v)
        g0 = np.sqrt(1 - Pu[2] * Pv[2]) - 1; gp = np.sqrt(1 - Pu[3] * Pv[3]) - 1
        c = np.cos(self.th); local = 0.5 * (g0 * (1 + c) + gp * (1 - c))
        x = np.zeros(2 * self.n)
        def fields(x):
            a, b = x[self.dof], x[self.dof + self.n]
            P1 = Pu[0] + np.einsum("eqk,ek->eq", self.b1, a); P2 = Pu[1] + np.einsum("eqk,ek->eq", self.b2, a)
            Q1 = Pv[0] + np.einsum("eqk,ek->eq", self.b1, b); Q2 = Pv[1] + np.einsum("eqk,ek->eq", self.b2, b)
            k = P1 * Q2 - P2 * Q1
            return P1, P2, Q1, Q2, k, 1 - P1 * Q1 - P2 * Q2 - 0.25 * k * k
        fl = fields(x)
        for it in range(maxit):
            P1, P2, Q1, Q2, k, D = fl
            if it == 0:                      # first step: only the second-order part of the area (linear equations, always solvable)
                k = 0 * k; D = 1 + 0 * D
            R = np.sqrt(D)
            kg = np.stack([Q2, -Q1, -P2, P1], -1)
            Dg = np.stack([-Q1, -Q2, -P1, -P2], -1) - 0.5 * k[..., None] * kg
            if it == 0: kg = 0 * kg
            H = -0.5 * kg[..., :, None] * kg[..., None, :]
            for (i, j, val) in ((0, 2, -1.0), (1, 3, -1.0), (0, 3, -0.5 * k), (1, 2, 0.5 * k)):
                H[..., i, j] += val; H[..., j, i] += val
            H = H / (2 * R)[..., None, None] - (it > 0) * Dg[..., :, None] * Dg[..., None, :] / (4 * D * R)[..., None, None]
            H *= self.W[..., None, None]; G = Dg * (self.W / (2 * R))[..., None]
            Z = np.zeros((len(self.b1), 16, 18, 4)); Z[:, :, :9, 0] = self.b1; Z[:, :, :9, 1] = self.b2; Z[:, :, 9:, 2] = self.b1; Z[:, :, 9:, 3] = self.b2
            rhs = np.bincount(self.ed.ravel(), np.einsum("eqai,eqi->ea", Z, G).ravel(), 2 * self.n)
            ZH = np.einsum("eqai,eqij->eqaj", Z, H)
            K = np.einsum("eqaj,eqbj->eab", ZH, Z, optimize=True)
            K = sp.csc_matrix((K.ravel(), (self.I, self.J)), shape=(2 * self.n, 2 * self.n))
            dx = sla.splu(K, permc_spec="MMD_AT_PLUS_A", diag_pivot_thresh=0.01, options=dict(SymmetricMode=True)).solve(-rhs)
            step = 1.0
            while True:
                fl = fields(x + step * dx)
                if fl[5].min() > 0:
                    break
                step *= 0.5
                if step < 1e-3 or it == 0:
                    raise ArithmeticError("no spacelike step")
            x = x + step * dx
            if it > 0 and step == 1.0 and abs(rhs @ dx) < tol ** 2 * 1e4:       # change of the area in the next step is far below 1e-16
                break
        else:
            raise ArithmeticError("no convergence")
        P1, P2, Q1, Q2, k, D = fl
        self.margin = D.min(); self.psi = x
        # The slice t = T(y,z), T = (lam U + V/lam)/2, contains the surface and is spacelike if |grad T| < 1.  Translations in x map the slice to itself, so the
        # translates of the surface foliate it by extremal surfaces and the surface has least area in the slice.  slope = min over lam of max |grad T|.
        n1, n2, n12 = P1 * P1 + P2 * P2, Q1 * Q1 + Q2 * Q2, P1 * Q1 + P2 * Q2
        self.slope = min(np.sqrt(np.max(l * l * n1 + n2 / (l * l) + 2 * n12)) / 2 for l in np.exp(np.linspace(-3, 3, 61)))
        F = (D - 1) / (np.sqrt(D) + 1)
        return float(np.sum(self.W * (F - local))), float(np.sqrt(abs(rhs @ dx))), it + 1

def bumped_line(lay, subset, h, eta):
    kind = str(lay["kind"]); L = lay["L"]
    def one(name, side):
        y0, w = lay[name]
        def f(sg):
            if lay.get("circle"):
                th = side * 2 * np.arctan(np.exp(sg)); c0 = np.radians(y0 if y0 <= 180 else y0 - 360)
                return bump((th - c0) / np.radians(w), kind) / (np.sin(th) * side)
            y = side * L * np.exp(sg)
            return bump((y - y0) / w, kind) * np.exp(-sg) / L
        return f
    names = ("p1", "p2", "q1", "q2")
    hp, hq = lay.get("hp", 1.0), lay.get("hq", 1.0)
    def total(cp, cq, side):
        fs = [one(n, side) for n in names]; co = [cp * hp * subset[0], cp * hp * subset[1], cq * hq * subset[2], cq * hq * subset[3]]
        return lambda sg: sum(c * f(sg) for c, f in zip(co, fs)) + 0 * sg
    return (total(-h, eta * h, 1), total(-h, eta * h, -1)), (total(eta * h, -h, 1), total(eta * h, -h, -1))

def mesh(lay, nt):
    """graded break points.  Element size ~ 1/density, density = 1 + sum over bumps of c/(half-width + distance); nt = number of elements per length pi at density 1.
    Doubling nt halves every element of the same smooth map, so the error has a regular expansion."""
    e = []
    for n in ("p1", "p2", "q1", "q2"):
        y0, w = lay[n]; pair = []
        for q in (y0 - w, y0 + w):
            if lay.get("circle"):
                q = q if q <= 180 else q - 360; pair.append(np.log(abs(np.tan(np.radians(q) / 2))))
            else:
                pair.append(np.log(abs(q) / lay["L"]))
        e.append((min(pair), max(pair)))
    lo, hi = min(q[0] for q in e) - 2.5, max(q[1] for q in e) + 2.5
    def breaks(lo, hi, spots, unit):
        t = np.linspace(lo, hi, 20001)
        d = np.ones_like(t)
        for c, r in spots: d = d + lay.get("grade", 0.35) / np.sqrt(r * r + (t - c) ** 2)
        I = np.concatenate([[0], np.cumsum(0.5 * (d[1:] + d[:-1]) * np.diff(t))]); n = int(np.ceil(I[-1] / unit)); return I, t, n
    base = np.pi / GRIDS["f0"]; mult = nt // GRIDS["f0"]
    I, t, n = breaks(lo, hi, sorted({(round(0.5 * (a + b), 12), round(0.5 * (b - a), 12)) for a, b in e}), base); bs = np.interp(np.linspace(0, I[-1], n * mult + 1), I, t)
    r = min(0.5 * (b - a) for a, b in e)
    I, t, n = breaks(0.0, np.pi, [(0.0, r), (np.pi, r)], base); n += n % 2; bt = np.interp(np.linspace(0, I[-1], n * mult + 1), I, t); bt[0], bt[-1] = 0.0, np.pi
    return bs, bt

def corner_exact(Om):
    """finite part per unit of ln r for a planar corner of opening Om: first integral of z = r h(phi), two one-dimensional integrals"""
    x, w = np.polynomial.legendre.leggauss(400); x = 0.5 * (x + 1); w = 0.5 * w
    def both(h0):
        q = np.sin(0.5 * np.pi * x); h = h0 * q; dh = h0 * 0.5 * np.pi * np.cos(0.5 * np.pi * x) * w       # h = h0 sin: removes the square root at h0
        E = (1 + h * h) * h0 ** 4 / (1 + h0 * h0) - h ** 4                                                    # h'^2 h^4 = (1+h^2) E
        hp = np.sqrt((1 + h * h) * E) / h ** 2
        ar = np.sqrt(1 + h * h + hp * hp) / (h * h * hp) - 1 / (h * h)
        return 2 * np.sum(dh / hp), 2 * np.sum(dh * ar) - 2 / h0
    lo, hi = 1e-3, 1e3
    for _ in range(200):
        mid = np.sqrt(lo * hi)
        if both(mid)[0] < Om: lo = mid
        else: hi = mid
    return both(mid)[1]

def straight_strip(dx, dt, n):
    """boosted straight strip, points (x,t) = -+(dx,dt)/2: cross-section x = -e^s cos a, z = e^s sin a, t = e^s tau; area per unit length int da e^-s sin^-2 a sqrt D,
    D = 1 + s'^2 - (tau' + tau s')^2.  Ritz method, Newton iteration with a numerical Hessian of the exact gradient."""
    x, w = np.polynomial.legendre.leggauss(80); a = 0.5 * np.pi * (x + 1); w = 0.5 * np.pi * w; c, sn = np.cos(a), np.sin(a)
    # symmetric under (x,t) -> -(x,t): s even, tau odd about a = pi/2
    k = np.arange(2, n + 2)[:, None]; e = sn ** k; de = k * sn ** (k - 1) * c      # s and tau contain all powers of sin a from the second on
    o = c * sn ** k; do = k * sn ** (k - 1) * c * c - sn ** (k + 1)
    r = 0.5 * dx; b = dt / dx
    def grad(v):
        s = v[:n] @ e; ds = v[:n] @ de; t = -b * c + v[n:] @ o; q = b * sn + v[n:] @ do + t * ds
        D = 1 + ds * ds - q * q; R = np.sqrt(D); W = w * np.exp(-s) / sn ** 2 / r
        # near a = 0 the integrand is 1/(r a^2): remove 1/sin^2 a, whose finite part over (0,pi) is 0; cutoff z = eps means a > eps/r
        val = np.sum(w / sn ** 2 / r * (np.exp(-s) * R - 1))
        gs = -(e @ (W * R)) + de @ (W * (ds - q * t) / R); gt = -(do @ (W * q / R)) - o @ (W * q * ds / R)
        return val, np.concatenate([gs, gt])
    v = np.zeros(2 * n)
    for _ in range(30):
        val, g = grad(v); H = np.stack([(grad(v + 1e-6 * i)[1] - grad(v - 1e-6 * i)[1]) / 2e-6 for i in np.eye(2 * n)], 1)
        d = np.linalg.lstsq(H, -g, rcond=1e-12)[0]; v = v + d
        if np.abs(d).max() < 1e-12: break
    return grad(v)[0]

def controls(ns):
    ok = True
    from math import gamma, pi, sqrt
    for dx, dt in ((1.0, 0.0), (1.0, 0.3), (1.4, 0.6)):
        ex = -4 * pi * (gamma(0.75) / gamma(0.25)) ** 2 / sqrt(dx * dx - dt * dt)
        vals = [straight_strip(dx, dt, n) for n in (4, 6, 8)]; good = abs(vals[-1] - ex) < 1e-6; ok &= good
        print(f"CONTROL strip dx={dx} dt={dt}: per unit length " + " ".join("%.10f" % q for q in vals) + f", exact {ex:.10f}, difference {vals[-1]-ex:+.1e}: {'PASS' if good else 'FAIL'}", flush=True)
    # corner of two rays with directions (u,v,y) = (a0,b0,1) and (ap,bp,-1): lies in a plane, depends only on the angle between the rays
    for name, (a0, b0, ap, bp) in (("static corner", (-0.4, 0.4, -0.3, 0.3)), ("corner in a tilted plane", (0.5, 0.2, 0.3, -0.35)), ("corner, one side displaced along u, one along v", (0.7, 0.0, 0.0, 0.6)),
                                   ("corner in one null plane", (0.7, 0.0, -0.3, 0.0))):
        n1, n2 = np.sqrt(1 - a0 * b0), np.sqrt(1 - ap * bp)
        co = (-1 - 0.5 * (a0 * bp + b0 * ap)) / (n1 * n2)
        ex = corner_exact(np.arccos(co)) if co > -1 + 1e-13 else 0.0 if abs(co + 1) < 1e-12 else None
        for n in ns:
            fem = Fem(np.linspace(0, 1, 3), np.linspace(0, np.pi, n + 1), periodic=True)
            const = lambda q: (lambda sg: q + 0 * sg)
            A, res, it = fem.solve((const(a0), const(ap)), (const(b0), const(bp)))
            print(f"CONTROL F {name}, {n} elements: per unit length {A:+.12f}" + (f", exact {ex:+.12f}, difference {A-ex:+.2e}" if ex is not None else f", cos = {co:.6f} below -1: timelike plane, no exact value used"), flush=True)
        if ex is not None:
            good = abs(A - ex) < 1e-6; ok &= good
            print(f"CONTROL F {name}: {'PASS' if good else 'FAIL'}")
    return ok

GRIDS = {"f0": 6, "f1": 12, "f2": 24, "f3": 48}
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "controls":
        ok = controls([int(q) for q in sys.argv[2].split(",")]); print("RESULT ALL CHECKS PASSED" if ok else "FAILED"); sys.exit(0 if ok else 1)
    lays = json.load(open("layouts.json")); name, hs, etas, grids = sys.argv[2:6]; lay = lays[name]
    subsets = [tuple(int(ch) for ch in q) for q in sys.argv[6].split(",")] if len(sys.argv) > 6 else [tuple((n >> (3 - i)) & 1 for i in range(4)) for n in range(16)]
    ok = True
    for g in grids.split(","):
        fem = Fem(*mesh(lay, GRIDS[g])); print(f"MESH {name} {g}: {fem.ns} x {fem.nt} elements, {2*fem.n} unknowns", flush=True)
        for h in map(float, hs.split(",")):
            for eta in map(float, etas.split(",")):
                for sub in subsets:
                    t = time.time()
                    try:
                        A, res, it = fem.solve(*bumped_line(lay, sub, h, eta))
                        print(f"AREA F {name} {h} {eta} {''.join(map(str, sub))} {g} {A:.17e} 0 {res:.1e} {it} {fem.margin:.3f} slope {fem.slope:.3f} {time.time()-t:.1f}s", flush=True); ok &= res < 1e-8
                    except ArithmeticError as e:
                        print(f"AREA F {name} {h} {eta} {''.join(map(str, sub))} {g} nan nan nan 0 0 {e}", flush=True); ok = False
    print("RESULT ALL CHECKS PASSED" if ok else "FAILED: an iteration did not converge")
