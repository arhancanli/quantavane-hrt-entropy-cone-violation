"""cert_arb.py: certified bracket for one maximin entropy (4G = 1) in ball arithmetic (Arb through python-flint, 90 bits).  Section 10 of the paper; names: see ../README.txt.
Variables rho in [0,1], theta = 2 pi q.  Density from the null gradients P = dU, Q = dV: G^2 = 1 - P.Q - (P x Q)^2/4.
Quadrature: tensor Gauss rule, error from the maximum of the integrand on the product of two ellipse boundaries.
usage: cert_arb.py trial.json h eta "uB uC uA uD vA vD vB vC" [processes] [tol] [only]     weights 0, 1, e (= eta); h, eta as fractions like 3/10"""
import sys, json, time, math
from fractions import Fraction
from flint import arb, acb, acb_poly, acb_series, ctx
ctx.prec = 90; t0 = time.time()
PI = arb.pi(); I = acb(0, 1); RE = 2.5; BIG = (RE + 1 / RE) / 2; NMAX = 54
q_ = lambda f: arb(f.numerator) / f.denominator
up = lambda x: float(x.abs_upper().upper()) * (1 + 1e-12) if isinstance(x, arb) else float(x.abs_upper()) * (1 + 1e-12)
lowa = lambda x: max(0.0, float(x.abs_lower()) * (1 - 1e-12))
class Bad(Exception): pass
TS = 0.3                                                                        # every cell must satisfy sup|rho_p| <= TS inf c1, c1 = (1-|q|^2)^(3/2)/(2 G^2), with the suprema of that cell
def tstar(T2, D1, R2): return math.sqrt(R2) * 2 * (1 + D1) / (1 - T2)**1.5 * (1 + 1e-12) if T2 < 1 else math.inf
E1, E0 = acb(arb(4) / 5, arb(3) / 5), acb(arb(4) / 5, -arb(3) / 5); W0 = (arb(3) / 4).atan()
pc = [Fraction(1)]
for _ in range(4): pc = [sum(pc[i - j] * c for j, c in enumerate((Fraction(5, 2), Fraction(-4), Fraction(5, 2))) if 0 <= i - j < len(pc)) for i in range(len(pc) + 2)]
def mom(k): return 2 * I * W0 if k == 0 else (E1**k - E0**k) / k                # int t^(k-1) dt along the arc
def gm(m): return sum(q_(pc[j + 4]) * (2 * W0 if j == m else 2 * ((j - m) * W0).sin() / (j - m)) for j in range(-4, 5)) / (2 * PI)
G0 = gm(0); RC = [acb(0)] * 8
for j in range(1, 5):
    for i in range(j): RC[j - 1 - i + 4] += q_(pc[j + 4]) * mom(i + 1)
    for i in range(1, j + 1): RC[4 - (j + 1 - i)] -= q_(pc[4 - j]) * mom(1 - i)
SER = acb_poly([acb(gm(m) * (2 if m else 1)) for m in range(81)])             # |x| <= 0.55: the tail beyond m = 80 is below 1e-15 for W, W', x W''
class Jet:
    """Taylor polynomial of W about the centre of a disc, with tails valid on radius r1 (complex) and r2 (real points)"""
    def __init__(s, ball, r1, r2):
        s.x0 = x0 = acb(ball.real.mid(), ball.imag.mid())
        if up(ball) < 0.55 and up(x0) + r1 < 0.55: s.x0 = acb(0); s.p = (SER, SER.derivative(), SER.derivative().derivative()); s.t = [(1e-15,) * 3] * 2; return
        d1, d0 = E1 - x0, E0 - x0; de = min(lowa(d1), lowa(d0)); D = min(0.95 * de, 0.6 * lowa(x0))
        if not D > 0 or r1 > 0.6 * D: raise Bad("jet")
        a, b = r1 / D, r2 / D; n = 8
        while n < NMAX and (1e6 * n * n * a**n > 1e-4 * r1 * r1 or 1e6 * n * n * b**n > 1e-14 * r2 * r2): n += 1
        ctx.cap = n + 1; x = acb_series([x0, 1]); xi = 1 / x; p = (arb(5) / 2 * (x + xi) - 4)**4; L = (d1 / d0).log(); L0 = L if float(L.imag.mid()) > -0.85 else L + 2 * PI * I
        if float((d1 / d0).real.mid()) < 0: L0 = (-(d1 / d0)).log() + PI * I               # the angle of the arc seen from a point of the disc lies in [w, pi + w]
        ls = [L0] + [((1 / d0)**k - (1 / d1)**k) / k for k in range(1, n + 1)]; x4 = xi**4; r = acb_series([0]);
        for c in reversed(RC): r = r * x + c
        w = (p * acb_series(ls) + r * x4) / (I * PI) - G0; cs = [w[k] for k in range(n + 1)]
        P = acb_poly(cs); s.p = (P, P.derivative(), P.derivative().derivative()); xm, xp = lowa(x0) - D, up(x0) + D
        Rm = sum(up(RC[l + 4]) * (xm**l if l < 0 else xp**l) for l in range(-4, 4)); la = max(math.log((up(d1) + D) / (lowa(d0) - D)), math.log((up(d0) + D) / (lowa(d1) - D)))
        Mw = 1 + ((2.5 * (xp + 1 / xm) + 4)**4 * (la + 12) + Rm) / 3.14; s.t = []
        for rr in (r1, r2): q = rr / D; N = n + 1; t = 2 * Mw * q**N / (1 - q)**3 * (1 + 1e-9); s.t.append((t, t * N / rr, t * N * N / rr / rr))
    def __call__(s, x, real):
        y = x - s.x0; t = s.t[real]; e = lambda r: acb(arb(0, r), arb(0, r)); w, w1, w2 = s.p[0](y) + e(t[0]), s.p[1](y) + e(t[1]), s.p[2](y) + e(t[2]); return w, w1, w1 + x * w2      # W, W', W' + x W''
CEN = (45, 225, 135, 315); ROT = [(I * PI * d / 180).exp() for d in CEN]
class Surface:
    def __init__(s, trial, h, eta, code):
        d = json.load(open(trial)) if trial != "0" else dict(M=0, K=1, scale=0, u=[[[0, 0]]], v=[[[0, 0]]], q=[[[0, 0]]], p=[[[0, 0]]]); s.M, s.K = d["M"], d["K"]
        s.co = [[acb_poly([acb(arb(a) / 2**d["scale"], arb(b) / 2**d["scale"]) for a, b in r]) for r in d[k]] for k in "uvqp"]; s.cc = [[acb_poly([acb(c.real, -c.imag) for c in p.coeffs()]) for p in e] for e in s.co]
        wt = lambda c: arb(0) if c == "0" else -q_(h) * (q_(eta) if c == "e" else 1); w = [wt(c) for c in code.split()]; s.u = w[:4]; s.v = [w[6], w[7], w[4], w[5]]; s.used = [b for b in range(4) if up(s.u[b]) + up(s.v[b]) > 0]
    def rows(s, c):                                                             # coefficients in x and x~ at one c
        out = []
        for e, f in zip(s.co, s.cc):
            A, B = [p(c) for p in e], [p(c) for p in f]; A1, B1 = [p.derivative()(c) for p in e], [p.derivative()(c) for p in f]
            out.append([(acb_poly(X), acb_poly([m * X[m] for m in range(1, len(X))]), acb_poly(X1)) for X, X1 in ((A, A1), (B, B1))])
        return out
class Point:
    def __init__(s, rho, eith, real):
        s.real = real; r2 = rho * rho; s.g = 1 / (1 + r2); s.c = (1 - r2) * s.g; s.s = 2 * rho * s.g; s.x = rho * eith; ei = 1 / eith; s.y = eith / (2 * s.g); s.xt = rho * ei; s.yt = ei / (2 * s.g); s.ct = (eith + ei) / 2; s.st = (eith - ei) / (2 * I); s.dn = 1 / (s.g * (1 + s.x) * (1 + s.xt))
def fields(S, z, rows, k):
    a, b = rows[k]; H = (a[0](z.x) + b[0](z.xt)) / 2; m1, m2 = a[1](z.x) * z.y, b[1](z.xt) * z.yt; D = (m1 + m2) / 2 - z.s * (a[2](z.x) + b[2](z.xt)) / 2; T = I * (m1 - m2) / 2; return H, D, T
def dual(z, H, D, T): return T - H * z.st * z.dn, -(D + H * z.c * z.ct * z.dn)            # z^2 rot((1 + s cos th) H) / c^2
def density(S, z, jets, rows):
    """integrands times the area element 4 rho/(1-rho^2)^2 = 2 s g/c^2, g = 1/(1+rho^2)"""
    Pa = [acb(0), acb(0)]; Qa = [acb(0), acb(0)]; c, s = z.c, z.s
    for b in S.used:
        r = ROT[b]; w, w1, w2 = jets[b][0](z.x / r, z.real)
        if z.real: v, v1, v2 = w.conjugate(), w1.conjugate(), w2.conjugate()
        else: v, v1, v2 = jets[b][1](z.xt * r, 0)
        e, f = z.y / r, z.yt * r; F = (w + v) / 2; a1, b1, a2, b2 = w1 * e, v1 * f, w2 * e, v2 * f; F1, F2, J1, J2 = (a1 + b1) / 2, (a2 + b2) / 2, (a1 - b1) / (2 * I), (a2 - b2) / (2 * I)
        k = (F + c * s * F1) * z.dn; g = (c * (c * F1 + F2 - k * z.ct), k * z.st - J1 - c * J2)
        for X, wt in ((Pa, S.u[b]), (Qa, S.v[b])):
            if up(wt) > 0: X[0] += wt * g[0]; X[1] += wt * g[1]
    c2 = c * c; f = []
    for k in range(2): H, D, T = fields(S, z, rows, k); f.append((c * D - 3 * s * H - c2 * H * z.ct * z.dn, c * (T + H * z.st * z.dn)))
    for k in range(2, 4): H, D, T = fields(S, z, rows, k); f.append(dual(z, H, D, T))
    P = [Pa[i] + c2 * f[0][i] for i in (0, 1)]; Q = [Qa[i] + c2 * f[1][i] for i in (0, 1)]
    PQ = P[0] * Q[0] + P[1] * Q[1]; J = P[0] * Q[1] - P[1] * Q[0]; E = PQ + J * J / 4
    if not (up(E) < 1): raise Bad("size")
    G = (1 - E).sqrt(); g1 = 1 / (1 + G); k = -E * g1 / (2 * G); j = J / (4 * G)             # 1/2 - 1/(2G) = k
    A = -(J * J / 4) * g1 - PQ * E * g1 * g1 / 2 - c2 * c2 * (f[0][0] * f[1][0] + f[0][1] * f[1][1]) / 2
    # G_U + V/2 = k V - j (V_b, -V_a),  G_V + U/2 = k U + j (U_b, -U_a);  G_T = G_U + G_V, G_X = G_V - G_U
    nu = (k * Q[0] - j * Q[1], k * Q[1] + j * Q[0]); nv = (k * P[0] + j * P[1], k * P[1] - j * P[0])
    rq = [nu[i] + nv[i] - c2 * ((f[0][i] + f[1][i]) / 2 + f[2][i]) for i in (0, 1)]; rp = [nv[i] - nu[i] + c2 * ((f[1][i] - f[0][i]) / 2 - f[3][i]) for i in (0, 1)]
    X2 = sum((Q[i] - P[i])**2 for i in (0, 1)) / 4; T2 = sum((Q[i] + P[i])**2 for i in (0, 1)) / 4; ci = 1 / c; w = 2 * s * ci * ci * z.g; R2 = rp[0]**2 + rp[1]**2
    if not (up(T2) < 0.9 and up(E) < 0.9 and up(R2) < 0.002): raise Bad("size")
    return (w * A, w * (1 + X2 / 2) / 2 * (rq[0]**2 + rq[1]**2), w * G**3 / (1 - T2)**2 * R2), (T2, E, R2)
GAUSS = {n: [arb.legendre_p_root(n, k, True) for k in range(n)] for n in (2, 4, 6, 8, 10, 12)}
_ph = lambda j, n, half: (I * arb(math.pi * (2 * j + 1) / n, math.pi / n * (1 + 1e-9))).exp()
ELL = lambda n: [(RE * e + 1 / (RE * e)) / 2 for e in (_ph(j, n, 0) for j in range(n))]
def supg(b):                                                                   # (1+4/pi^2)^(1/2) sup|f'(s) + f(s) tan((cen+s)/2)|, f = y^4, y = 5 cos s - 4, f' = -20 y^3 sin s; interval bound on 600 pieces of the support
    cen = min(CEN[b], 360 - CEN[b]) * math.pi / 180; w = 0.6435011088; m = 0; n = 600; e = 1e-9                                                              # (positions beyond 180 degrees: mirror image)
    for i in range(n):
        a, a1 = -w + 2 * w * i / n - e, -w + 2 * w * (i + 1) / n + e; y0, y1 = sorted((max(0, 5 * math.cos(a) - 4), max(0, 5 * math.cos(a1) - 4))); y1 = min(1.0, y1 + e) if a * a1 > 0 else 1.0; y0 = max(0, y0 - e); lo, hi = -20 * math.sin(a1) + y0 * math.tan((cen + a) / 2) - e, -20 * math.sin(a) + y1 * math.tan((cen + a1) / 2) + e
        m = max(m, y1**3 * max(abs(lo), abs(hi)))
    return m * 1.1855 * (1 + 1e-9)
SG = [supg(b) for b in range(4)]
def far(b, th, r):
    d = abs(math.remainder(th - CEN[b] * math.pi / 180, 2 * math.pi)) - r; w = 0.6435011088
    if d < w + 0.1: return None                                                # beside or near the support: the global bound SG is used (supports are 0.283 apart, cells below 0.02: never two bumps)
    n = 160; dt = 2 * w / n; return 3 / (2 * math.pi) * (1 + 1e-9) * sum((5 * math.cos(min(abs(-w + i * dt), abs(-w + i * dt + dt))) - 4 + 1e-12)**4 / (1 - max(0, math.cos(max(0, d - (-w + i * dt + dt)))))**2 * dt for i in range(n))
def crude(S, r0, r1, thc, thr):
    """bounds on a small real cell without analyticity (paper, Section 10.3, cells at the nine points); returns three bounds, sup T2, sup E, sup |rho_p|^2, or None"""
    near, fr = [0, 0], [0, 0]
    for b in S.used:
        for k, wt in enumerate((S.u[b], S.v[b])):
            if up(wt) > 0:
                f = far(b, thc, thr)
                if f is None: near[k] += up(wt) * SG[b]
                else: fr[k] += up(wt) * f
    if near[0] and near[1]: return None
    rho = arb((r0 + r1) / 2, (r1 - r0) / 2 + 1e-14); e = (I * arb(thc, thr + 1e-14)).exp(); g = 1 / (1 + rho * rho); c = (1 - rho * rho) * g; s = 2 * rho * g; cm = min(1.0, up(c)); dl = lowa((1 + s * e.real))
    class z: pass
    z.x, z.xt, z.y, z.yt, z.s = rho * e, rho * e.conjugate(), e / (2 * g), e.conjugate() / (2 * g), s; rows = S.rows(acb(c)); v = []
    for k in range(4): H, D, T = fields(S, z, rows, k); v.append((up(H), up(c * D), up(c * T)))
    b0, b1 = (x[1] + x[2] + 3 * x[0] for x in v[:2]); i = 0 if near[0] else 1; F = fr[1 - i] + (b1 if i == 0 else b0); O = near[i] + cm**2 * (fr[i] + (b0 if i == 0 else b1)); m1 = F * O; m0 = m1 * cm**2; tot = O + cm**2 * F
    if m0 > 0.4 or tot / 2 > 0.98: return None
    ar = 2 * thr * (up(arb((1 - r0 * r0) / (1 + r0 * r0) + 1e-14)) - (1 - r1 * r1) / (1 + r1 * r1)) * (1 + 1e-9); base = m1 / 2 * (1 + 3 * m0) * math.hypot(O, cm**2 * F) + (b0 + b1) / 2; out = [ar * cm**2 * (m1**2 / 6 + b0 * b1 / 2)]; R = 0
    for k in (2, 3): r = cm * base + v[k][1] + v[k][2] + v[k][0] * min(2, cm / dl if dl > 0 else 2) * (1 + 1e-9); out.append(ar * r * r * ((1 + tot**2) / 2 if k == 2 else 1.75 / (1 - tot**2 / 4)**2)); R = (r * cm)**2
    q = tstar((tot / 2)**2, m0 + m0 * m0 / 4, R)
    return (out, (tot / 2)**2, m0 + m0 * m0 / 4, q) if q <= TS else None
def analytic(S, r0, r1, a, b, tol):
    rc, rh = (arb(r0) + r1) / 2, (arb(r1) - r0) / 2; qc, qh = PI * (arb(a) + b), PI * (arb(b) - a); fr, fh = float(rh.mid()), float(qh.mid())
    if 2 * max(fr, fh) > 0.9: raise Bad("large")
    R1 = acb(arb(rc.mid(), BIG * fr * (1 + 1e-9)), arb(0, BIG * fr * (1 + 1e-9))); T1 = acb(arb(qc.mid(), BIG * fh * (1 + 1e-9)), arb(0, BIG * fh * (1 + 1e-9))); e = (I * T1).exp(); x, xt = R1 * e, R1 / e
    if lowa(1 + x) == 0 or lowa(1 + xt) == 0 or lowa(1 + R1 * R1) == 0: raise Bad("den")
    x00 = rc * (I * qc).exp(); jets = {}
    # |rho e^{i th} - rho_c e^{i th_c}| <= |d rho| e^{|Im th|} + rho_c |e^{i d th} - 1|
    dth = BIG * fh; r1b = (BIG * fr * math.exp(dth) + float(rc.mid()) * (math.exp(dth) - 1)) * (1 + 1e-9) + 1e-20; r2b = math.hypot(fr, fh) * (1 + 1e-9) + 1e-20
    for k in S.used: jets[k] = (Jet(x00 / ROT[k], r1b, r2b), Jet(x00.conjugate() * ROT[k], r1b, r2b))
    M, ax = [0] * 3, [0] * 3; nt, nh = 14, 14; et = ELL(nt); Rs = [rc + rh * u for u in et]; Es = [(I * (qc + qh * u)).exp() for u in et[:nh // 2]]            # the other half gives conjugate values
    for r in Rs:
        rows = None
        for e in Es:
            z = Point(r, e, False); rows = rows or S.rows(z.c); o, t = density(S, z, jets, rows)
            if not all(math.isfinite(up(q)) for q in o + t): raise Bad("size")          # a nan must not be lost in max()
            for k in range(3): M[k] = max(M[k], up(o[k])); ax[k] = max(ax[k], up(t[k]))
    if not all(math.isfinite(m) for m in M): raise Bad("size")
    ax[2] = tstar(*ax)
    if not ax[2] <= TS: raise Bad("t*")
    area = 4 * fr * fh; n = None
    for N in GAUSS:
        er = 32 * RE**(-(2 * N - 1)) / (RE - 1) * fr * fh * (1 + 1e-9)
        if all(M[k] * er <= tol * (1 if k else 0.5) * (area / 10 + 2e-4) for k in range(3)): n = N; break
    if n is None: raise Bad("gauss")
    tot = [arb(0)] * 3; es = [((I * (qc + qh * y)).exp(), wy) for y, wy in GAUSS[n]]
    for u, wu in GAUSS[n]:
        rows = None
        for e, wy in es:
            z = Point(acb(rc + rh * u), e, True); rows = rows or S.rows(z.c); o, _ = density(S, z, jets, rows)
            for k in range(3): tot[k] += wu * wy * o[k].real
    return [t * rh * qh for t in tot], [m * er for m in M], ax
def run(job):
    S, cell, tol = job; st = [cell]; val = [arb(0)] * 3; ge = [0.0] * 3; cr = [0.0] * 3; sup = [0.0] * 3; cnt = [0, 0, 0]; why = {}
    while st:
        r0, r1, a, b = st.pop(); size = max(r1 - r0, 2 * math.pi * (b - a)); cnt[2] += 1
        try:
            v, g, ax = analytic(S, r0, r1, a, b, tol); val = [x + y for x, y in zip(val, v)]; ge = [(x + y) * (1 + 1e-15) for x, y in zip(ge, g)]; sup = [max(x, y) for x, y in zip(sup, ax)]; cnt[0] += 1; continue
        except (Bad, ZeroDivisionError) as ex: why[str(ex)[:6]] = why.get(str(ex)[:6], 0) + 1
        if size < 0.02:
            c = crude(S, r0, r1, math.pi * (a + b), math.pi * (b - a) * (1 + 1e-12))
            if c and c[0][0] < 2e-11 and max(c[0][1:]) < 5e-11: cr = [(x + y) * (1 + 1e-15) for x, y in zip(cr, c[0])]; sup = [max(x, y) for x, y in zip(sup, c[1:])]; cnt[1] += 1; continue
        if size < 1e-4: raise RuntimeError(f"FAILED at {r0} {a}")
        rm, m = (r0 + r1) / 2, (a + b) / 2; dr, dh = r1 - r0, 2 * math.pi * (b - a)
        st += [(r0, rm, a, b), (rm, r1, a, b)] if dr > 1.6 * dh else [(r0, r1, a, m), (r0, r1, m, b)] if dh > 1.6 * dr else [(r0, rm, a, m), (r0, rm, m, b), (rm, r1, a, m), (rm, r1, m, b)]
    return [(x.mid().str(25), float(x.rad()) * (1 + 1e-9)) for x in val], ge, cr, sup, cnt, why
def _job(a): return run((_S, a[0], a[1]))
def base(): return [(0, .5, j / 8, (j + 1) / 8) for j in range(8)] + [(a, b, j / 32, (j + 1) / 32) for a, b in ((.5, .75), (.75, .875), (.875, 1)) for j in range(32)]
if __name__ == "__main__":
    trial, h, eta, code = sys.argv[1], Fraction(sys.argv[2]), Fraction(sys.argv[3]), sys.argv[4]; np_, tol = int(sys.argv[5]) if len(sys.argv) > 5 else 1, float(sys.argv[6]) if len(sys.argv) > 6 else 1e-8; S = None
    cells = base(); cells = cells if len(sys.argv) < 8 else [tuple(map(float, c.split(","))) for c in sys.argv[7].split()]
    from multiprocessing import get_context
    mp = get_context("fork"); S = Surface(trial, h, eta, code); globals()["_S"] = S
    if np_ > 1:
        with mp.Pool(np_) as pool: res = pool.map(_job, [(c, tol) for c in cells], chunksize=1)
    else: res = [run((S, c, tol)) for c in cells]
    val = [sum((arb(r[0][k][0]) + arb(0, r[0][k][1]) + arb(0, 1e-24) for r in res), arb(0)) for k in range(3)]; ge, cr = ([math.fsum(r[i][k] for r in res) * (1 + 1e-12) for k in range(3)] for i in (1, 2)); sup = [max(r[3][k] for r in res) for k in range(3)]; cnt = [sum(r[4][k] for r in res) for k in range(3)]
    why = {}; [why.__setitem__(k, why.get(k, 0) + v) for r in res for k, v in r[5].items()]
    ts = sup[2]; kp = 2 / (1 + math.sqrt(1 - ts))**2 * (1 + 1e-12)                       # ts <= TS: maximum over the cells of the ratio of each cell
    e0 = float(val[0].rad()) * (1 + 1e-9) + ge[0] + cr[0]; Eq, Ep = (max(0, float(val[k].mid())) * (1 + 1e-12) + float(val[k].rad()) * (1 + 1e-9) + ge[k] + cr[k] for k in (1, 2)); Ep *= kp
    print(f"cells {cnt[0]} crude {cnt[1]} tried {cnt[2]} splits {why} time {time.time() - t0:.1f} s; errors I: gauss {ge[0]:.1e} crude {cr[0]:.1e}; Eq {ge[1]:.1e} {cr[1]:.1e}; Ep {ge[2]:.1e} {cr[2]:.1e}")
    good = ts <= TS and sup[0] < 0.98 and sup[1] < 0.99 and max(e0, Eq, Ep) < 1e-6 and math.isfinite(float(val[0].mid()))
    print(f"{'FAILED' if not good else 'RESULT' if len(sys.argv) < 8 else 'PARTIAL'} I {float(val[0].mid()):.13e} +- {e0:.2e} Eq <= {Eq:.4e} Ep <= {Ep:.4e} sup|dT| <= {math.sqrt(sup[0]):.4f} sup|1-G^2| <= {sup[1]:.4f} t* <= {ts:.4f}")
    sys.exit(0 if good else 1)
