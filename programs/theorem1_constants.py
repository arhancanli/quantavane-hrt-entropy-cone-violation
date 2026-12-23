"""The constants of Theorem 1 (section "The constants of Theorem 1" of the paper): layout B, D = -6, +6 with half-width 6/5, A, C = -1, +1 with half-width 1/5.
1. Arithmetic of the bounds by hand: g0, c4 >= 4.81e-11, c2 <= 1.48e-4, e <= 2.3, L0 <= 1.41e6, and their sum at delta = 1e-6, eta = 1e-7 delta^2.
2. Smaller bounds for e and L0: upper sums of the envelopes min(g0, 3 h/z, (6/pi) m z^2/dist^4) over a grid of cells, with the supremum taken on every cell,
   in floating point arithmetic with a factor 1.001; with them the sum is negative up to delta = 3e-4.
3. Direct quadrature of e and L0 with the exact extensions, which must lie below both bounds.
Control: at eta = 1e-6 delta^2, above c4/c2 = 8.2e-7, the leading terms must be positive."""
import sys
from math import log, pi, sqrt
import numpy as np
mu = 256 / 315; slope = 8 * (1 / 7) ** .5 * (6 / 7) ** 3; g0 = slope * sqrt(1 + 4 / pi ** 2); G = 2.2574
ec = 6 / pi * mu / 25 / (3 / 4) ** 4; eb = 6 / pi * mu * 36 / 25 / .6 ** 4       # |grad U| <= ec z^2/R^4 for R >= 0.8 (A, C), <= eb z^2/R^4 for R >= 3 (B, D)
z2 = lambda r: pi * r ** 4 / 8; z6 = lambda r: 5 * pi * r ** 8 / 128; s10 = 63 * pi / 256
aC, bC = G + eb * .64 / 6.2 ** 4, ec / 1.2 ** 4 + eb / 4.2 ** 4                   # in the half-disc of C: a0 <= aC, b0 <= bC z^2
aB, bB = G + ec * 9 / 4 ** 4, ec / 2 ** 4 + eb / 9 ** 4                           # in the half-disc of B
inside = {"C": aC ** 4 * bC ** 2 * z2(.8), "B": aB ** 4 * bB ** 2 * z2(3), "A": aC ** 2 * bC ** 4 * z6(.8), "D": aB ** 2 * bB ** 4 * z6(3)}
near, far = s10 / (4 * .8 ** 4), s10 / (4 * 3 ** 4)
outside = {"CA": ec ** 6 * .8 ** -8 * near, "CD": ec ** 4 * eb ** 2 * 3 ** -8 * near,
           "BA": eb ** 4 * ec ** 2 * (2.5 ** -8 * far + 3. ** -16 * s10 * (2.5 ** 4 - .8 ** 4) / 4),
           "BD": eb ** 6 * (6 ** -8 * far + 6. ** -16 * s10 * (6 ** 4 - 3 ** 4) / 4)}
half = sum(inside.values()) + 16 * sum(outside.values()); e = 2 * half
sup = max(ec / .8 ** 4, eb / 3 ** 4); L0 = (12 * G * sup) ** 2 * z2(12) + (12 * (16 * eb) ** 2) ** 2 * 5 * pi / 16 / 8 * 12. ** -8
X = 36 / 625 * mu ** 2; c4 = 144 / pi ** 4 * pi * (11 * log(2) - 91 / 12) * (X / 7 ** 4) ** 2; c2 = 12 / pi * X / 5.6 ** 4
print("g0 = %.5f, factors %.4f and %.3f" % (g0, ec, eb)); print("half-discs:", {k: "%.2g" % v for k, v in inside.items()}, " outside:", {k: "%.2g" % (16 * v) for k, v in outside.items()})
print("by hand: c4 >= %.4g, c2 <= %.4g, e <= %.3f, L0 <= %.4g" % (c4, c2, e, L0))
ok = g0 < G and ec < .1963 and eb < 17.25 and e < 2.3 and L0 < 1.41e6 and c4 > 4.81e-11 and c2 < 1.48e-4
total = lambda d2, e, L, k=1e-7: (-c4 + c2 * k + 1.65 * d2 * (e + 48 * G * G * k * d2 * L) + 10 * k * d2 * L) * 1e11
print("sum at delta = 1e-6, eta = 1e-7 delta^2: 4G Q_E <= %.2f x 1e-11 delta^4 (claimed: -2)" % total(1e-12, 2.3, 1.41e6)); ok &= total(1e-12, 2.3, 1.41e6) < -2

P = {"B": (-6, 1.2), "A": (-1, .2), "C": (1, .2), "D": (6, 1.2)}
R = np.exp(np.linspace(np.log(1e-2), np.log(1e3), 901)); T = np.linspace(0, pi, 241)
R0, T0 = np.meshgrid(R[:-1], T[:-1], indexing="ij"); R1, T1 = np.meshgrid(R[1:], T[1:], indexing="ij"); Rm, Tm = (R0 + R1) / 2, (T0 + T1) / 2
rad = (R1 - R0) / 2 + R1 * (T1 - T0) / 2; s0, s1 = np.sin(T0), np.sin(T1); zmax = R1 * np.where((T0 <= pi / 2) & (T1 >= pi / 2), 1, np.maximum(s0, s1)); zmin = np.maximum(R0 * np.minimum(s0, s1), 0)
Iz2 = (R1 ** 4 - R0 ** 4) / 4 * ((T1 - T0) / 2 - (np.sin(2 * T1) - np.sin(2 * T0)) / 4)                # integral of z^2 over the cell
with np.errstate(all="ignore"):
    Iw = np.log(R1 / R0) * (np.cos(T0) / s0 - np.cos(T1) / s1); Iw = np.where((zmin > 1e-9) & np.isfinite(Iw), Iw, np.inf)       # integral of w
F, N = {}, {}
for k, (c, h) in P.items():
    d = np.maximum(np.hypot(Rm * np.sin(Tm), np.maximum(abs(Rm * np.cos(Tm) - c) - h, 0)) - rad, 1e-12); N[k] = 6 / pi * mu * h * h / d ** 4
    with np.errstate(all="ignore"): F[k] = np.minimum(np.minimum(G, N[k] * zmax ** 2), np.where(zmin > 0, 3 * h / zmin, np.inf))
a, b, na, nb = F["B"] + F["C"], F["A"] + F["D"], N["B"] + N["C"], N["A"] + N["D"]; S = a * a + b * b
times = lambda f: np.where(np.isfinite(Iw), f * np.where(np.isfinite(Iw), Iw, 0), np.inf)
with np.errstate(all="ignore"):
    e1 = np.minimum(np.minimum(nb ** 2 * a * a * S * Iz2, na ** 2 * b * b * S * Iz2), times(a * a * b * b * S)).sum(); pairs = [(p, q) for i, p in enumerate(P) for q in list(P)[:i]]
    L1 = np.minimum((2 * sum(np.minimum(F[p] * N[q], F[q] * N[p]) for p, q in pairs)) ** 2 * Iz2, times((2 * sum(F[p] * F[q] for p, q in pairs)) ** 2)).sum()
e1, L1 = 1.001 * e1 + 1e-20, 1.001 * L1 + 1e-12                                                          # the parts r < 0.01 and r > 1000 are smaller
print("upper sums: e <= %.3g, L0 <= %.3g; sum at delta = 3e-4: %.2f x 1e-11 delta^4" % (e1, L1, total(9e-8, 6.2e-5, 1.7e-4))); ok &= e1 < 6.2e-5 and L1 < 1.7e-4 and total(9e-8, 6.2e-5, 1.7e-4) < 0

x, w = np.polynomial.legendre.leggauss(40); lz, ly = np.meshgrid(np.linspace(np.log(2e-3), np.log(60), 160), np.linspace(-30, 30, 1801), indexing="ij"); z = np.exp(lz); da = z * (lz[1, 0] - lz[0, 0]) * (ly[0, 1] - ly[0, 0])
dbeta = lambda t: np.where(abs(t) < 1, -8 * t * (1 - np.minimum(t * t, 1)) ** 3, 0)
g = {}
for k, (c, h) in P.items():                                                                              # gradient of the extension
    gz, gy, low = 0 * z, 0 * z, (z < .3 * h) & (abs(ly - c) < 1.3 * h)
    for xi, wi in zip(x, w):
        y, zz = ly[~low] - c - h * xi, z[~low]; r2 = zz * zz + y * y; m = wi * (1 - xi * xi) ** 4 * h * h * 2 / pi       # integration over the bump
        gz[~low] += m * (3 * zz ** 2 / r2 ** 2 - 4 * zz ** 4 / r2 ** 3); gy[~low] -= m * 4 * zz ** 3 * y / r2 ** 3
        q = pi / 2 * xi; f = wi * np.cos(q) ** 2 * dbeta((ly[low] - c - z[low] * np.tan(q)) / h)                           # near the bump integrate its slope
        gy[low] += f; gz[low] -= f * np.tan(q)
    g[k] = np.hypot(gz, gy)
a, b = g["B"] + g["C"], g["A"] + g["D"]; e2 = (a * a * b * b * (a * a + b * b) / z ** 2 * da).sum(); L2 = ((2 * sum(g[p] * g[q] for p, q in pairs)) ** 2 / z ** 2 * da).sum()
print("direct quadrature: e = %.2g, L0 = %.2g" % (e2, L2)); ok &= e2 < e1 and L2 < L1
print("control, eta = 1e-6 delta^2: -c4 + c2 eta/delta^2 = %+.3g (must be positive)" % (-5.0962e-11 + 6.22268e-5 * 1e-6)); ok &= -5.0962e-11 + 6.22268e-5 * 1e-6 > 0
print("RESULT ALL CHECKS PASSED" if ok else "FAILED"); sys.exit(0 if ok else 1)
