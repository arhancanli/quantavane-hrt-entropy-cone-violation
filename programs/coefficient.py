"""The coefficient c4 = (144/pi^4) int a b c d K / (|yB-yC|^4 |yA-yD|^4) of the paper.
1. K(0) = pi (11 ln 2 - 91/12) and K at |sin phi| = 7/25, in ball arithmetic (python-flint), and the bounds for c4 and c2 of the explicit layout of Theorem 1.
2. The closed form of K in the cross-ratio T against the integral, and against a direct integral over the hyperbolic plane in an order that is not interlaced.
3. c4 for the layouts of the numerical section by Gauss quadrature, and the two sign changes for orders that are not interlaced."""
import json, math, sys
from math import comb, pi
import numpy as np
from flint import acb, arb, ctx, fmpq
ok = True; ctx.prec = 80; PI = arb.pi()
def K_ball(sn):
    def f(x, analytic):
        c, s = x.cos(), x.sin(); t = acb(0)
        for sign in (1, -1):
            m = (1 + sign * sn * (2 * x).sin()).sqrt(analytic=analytic); a = c + s + m; t += (a + 4 * s) / (m * a ** 5)
        return c ** 3 * t
    return (PI / 2 * acb.integral(f, acb(0), acb(PI / 2))).real
K0 = PI * (11 * arb(2).log() - arb(91) / 12); d = K_ball(arb(0)) - K0
print("K(0) =", K0.str(15), "| integral minus closed form contains 0, radius below 1e-15:", d.contains(0) and d.rad() < 1e-15); ok &= d.contains(0) and d.rad() < arb(1e-15)
Kmax = K_ball(arb(7) / 25)                      # |sin phi| <= 7/25 on the supports of the explicit layout, and K grows with |sin phi|
moment = lambda k: fmpq(0) if k % 2 else sum((fmpq(2 * (-1) ** i * comb(4, i), 2 * i + k + 1) for i in range(5)), fmpq(0))
mu = moment(0); X = fmpq(0); N = 24             # [bc] = [ad]: expand (7 + 6x/5 + x'/5)^-4, ratio at most 1/5
for k in range(N):
    X += fmpq((-1) ** k * comb(k + 3, 3)) / fmpq(7) ** (k + 4) * sum((comb(k, i) * fmpq(6, 5) ** i * fmpq(1, 5) ** (k - i) * moment(i) * moment(k - i) for i in range(k + 1)), fmpq(0))
pre = fmpq(36, 625); tail = arb(pre * mu * mu) / 7 ** 4 * sum(comb(k + 3, 3) * arb(fmpq(1, 5)) ** k for k in range(N, N + 60)) * (1 + arb(2) ** -60)
X = arb(pre * X) + tail * arb(0, 1)
low, high, c2 = 144 / PI ** 4 * K0 * X * X, 144 / PI ** 4 * Kmax * X * X, 12 / PI * X
print("Theorem 1 layout: [bc] = [ad] =", X.str(10), " c4 between", low.lower().str(6), "and", high.upper().str(6), " c2 =", c2.str(8), " c4/c2 >=", (low / c2).lower().str(5))
ok &= bool(low > arb("4.81e-11")) and bool(c2 < arb("1.48e-4"))

def K_closed(T):
    return -pi / 192 * ((9 + 15 * T) * np.log(T * T) / (1 - T) ** 5 + (24 - 15 * T) * np.log((1 - T) ** 2) / T ** 5 + (48 - 198 * T + 313 * T ** 2 - 230 * T ** 3 + 115 * T ** 4) / (T * (1 - T)) ** 4)
worst = max(abs(K_closed((1 - sn) / 2) / float(K_ball(arb(sn)).mid()) - 1) for sn in (-.6, -.3, 0, .1, .28, .5, .7))
print("closed form against the integral at seven crossing angles: largest relative difference %.1e" % worst); ok &= worst < 1e-10
def K_direct(yb, yc, ya, yd, n=400):            # half-plane, order not interlaced; y + i z = tan of a disc angle, trapezoid in the angle, Gauss in c
    x, w = np.polynomial.legendre.leggauss(n); c, w = (x + 1) / 2, w / 2; th = 2 * pi * (np.arange(4 * n) + .5) / (4 * n)
    rho = np.sqrt((1 - c) / (1 + c))[:, None]; q = rho * np.exp(1j * th); zeta = 1j * (1 - q) / (1 + q); y, z = zeta.real, zeta.imag
    r = lambda p: z / (z * z + (y - p) ** 2)
    s = r(yb) * r(yc) * (yb - yc) ** 2          # sin^2 of the angle at which the segment is seen
    v = (r(ya) * r(yd) * r(yb) * r(yc)) ** 2 * (1 - 8 * s + 8 * s * s)
    return ((w / c ** 2)[:, None] * v).sum() * 2 * pi / (4 * n) * ((yb - yc) * (ya - yd)) ** 4
for pts in ((-.5, .5, 1.5, -1.5), (-1., .4, 1.9, -2.2), (-1.3, .8, -.4, 2.)):
    yb, yc, ya, yd = pts; T = (ya - yb) * (yc - yd) / ((ya - yd) * (yc - yb)); a, b = K_direct(*pts), K_closed(T)
    print("yB, yC, yA, yD = %s, T = %+.4f: direct integral %+.8f, closed form %+.8f" % (pts, T, a, b)); ok &= abs(a - b) < 1e-6 * max(1, abs(b))

x, w = np.polynomial.legendre.leggauss(24); w = w * (1 - x * x) ** 4
for name, lay in json.load(open("layouts.json")).items():
    circle = bool(lay.get("circle")); g = lambda k: (np.radians(lay[k][0] + lay[k][1] * x), np.radians(lay[k][1]) * w) if circle else (lay[k][0] + lay[k][1] * x, lay[k][1] * w)
    (b, wb), (c, wc), (a, wa), (d, wd) = (g(k) for k in ("p1", "p2", "q1", "q2"))
    B, C, A, D = np.meshgrid(b, c, a, d, indexing="ij"); W = np.einsum("i,j,k,l->ijkl", wb, wc, wa, wd)
    r = (lambda p, q: 2 * np.sin((p - q) / 2)) if circle else (lambda p, q: p - q)
    T = r(A, B) * r(C, D) / (r(A, D) * r(C, B)); c4 = 144 / pi ** 4 * (W * K_closed(T) / (r(B, C) * r(A, D)) ** 4).sum()
    print("layout %-6s: c4 = %+.6e" % (name, c4)); ok &= abs(c4 / {"square": 8.840248e-5, "near": 1.685024e-5, "nested": -3.915847e-4}[name] - 1) < 1e-5
chi = np.arange(20, 2000) / 2000; k = K_closed(1 / chi); at = [0.5 * (chi[i] + chi[i + 1]) for i in range(len(chi) - 1) if k[i] * k[i + 1] < 0]
print("orders that are not interlaced: K changes sign at chi =", ["%.4f" % v for v in at], "| K at chi = 0.1, 0.5, 0.97:", ["%+.2e" % K_closed(1 / v) for v in (.1, .5, .97)])
ok &= len(at) == 2 and abs(at[0] - .1922) < 5e-4 and abs(at[1] - .9425) < 5e-4
print("RESULT ALL CHECKS PASSED" if ok else "FAILED"); sys.exit(0 if ok else 1)
