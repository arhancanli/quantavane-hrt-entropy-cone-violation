"""The constants in the existence proof (section "Existence" of the paper).
1. The four kernel integrals of the solution operator, against the bounds 1, 5/2, 1, 2 that give the factor 5.5.
2. int |k| |beta^(k)| dk for the profile (1 - s^2)^4: bound 4.60 from exact integrals, and the true value.
3. delta_1 = min((12.1 (B+1)^3)^(-1/2), 0.01/(B+1)) with B = 4 (1 + 1/e) 4.60, and the majorants 1.1 and 3.4 for the nonlinear terms.
4. The Green function, tested in the weak form of the equation.  Control: with a wrong sign of one term the residual must be large."""
import sys
from fractions import Fraction
from math import comb, e, pi, sqrt
import numpy as np
from scipy.special import exp1, shichi
x = np.geomspace(1e-3, 300, 60001); em = np.exp(-x); sh = (1 - np.exp(-2 * x)) / 2; ch = (1 + np.exp(-2 * x)) / 2         # sinh, cosh times e^-x
low = np.minimum(x, 30)
shi = np.where(x < 30, shichi(low)[0] * np.exp(-low), .5 / x * (1 + 1 / x + 2 / x ** 2 + 6 / x ** 3 + 24 / x ** 4))        # Shi(x) e^-x
e1 = np.where(x < 30, exp1(low) * np.exp(low), 1 / x * (1 - 1 / x + 2 / x ** 2 - 6 / x ** 3))                               # E1(x) e^x
kernel = {"G": (1 - (1 + x) * em, 1), "d'G": ((1 + x) * shi + (x * ch - sh) * e1, 2.5), "dG": (2 * sh - x * em, 1), "d d'G": (x * shi + x * sh * e1, 2)}
print("kernel integrals, largest value (bound):", ", ".join("%s %.4f (%g)" % (k, v.max(), b) for k, (v, b) in kernel.items()))
ok = all(v.max() <= b + 1e-12 for v, b in kernel.values())
margin = (3 * x * (1 + x) * ch / sh - (1 + 5 * x + x * x)).min(); print("least value of 3x(1+x)coth x - (1+5x+x^2): %.3f; largest Shi (1+x)/(3 sinh x): %.4f" % (margin, (shi * (1 + x) / (3 * sh)).max())); ok &= margin > 0
I = lambda n, m: sum(Fraction(2 * (-1) ** i * comb(n, i), 2 * i + 2 * m + 1) for i in range(n + 1))                         # integral of s^(2m) (1-s^2)^n
n1, n2 = 64 * I(6, 1), 64 * (49 * I(4, 2) - 14 * I(4, 1) + I(4, 0)); bound = sqrt((n1 + n2) / 2)
k = np.linspace(0, 200, 4001); s, w = np.polynomial.legendre.leggauss(120); f = (w * (1 - s * s) ** 4 * np.cos(np.outer(k, s))).sum(1) / (2 * pi)
true = 2 * ((k * abs(f))[1:] + (k * abs(f))[:-1]).sum() / 2 * (k[1] - k[0])
print("int beta'^2 = %s = %.4f, int beta''^2 = %s = %.4f; int |k||beta^| <= %.4f, true value %.4f" % (n1, n1, n2, n2, bound, true)); ok &= true < bound < 4.60
B = 4 * (1 + 1 / e) * 4.60; d1 = min((12.1 * (B + 1) ** 3) ** -.5, .01 / (B + 1)); print("B = %.2f, delta_1 = %.3g" % (B, d1)); ok &= B < 25.2 and d1 > 3.8e-4
g = lambda t: (1 - t - t * t / 4) ** -.5; t = 1e-3; dg = (1 + t / 2) / 2 * g(t) ** 3                                        # majorants at R^2 = 1e-3
cubic, lip = ((g(t) - 1) + t * g(t) / 2) / t, ((g(t) - 1) + t * dg + t * g(t) + t * t * dg / 2) / t + dg + g(t) / 2 + t * dg / 2
print("nonlinear terms at R^2 = 1e-3: |N| <= %.4f R^3 (1.1), Lipschitz constant of the sum <= %.4f R^2 (3.4)" % (cubic, lip)); ok &= cubic < 1.1 and lip < 3.4
x = np.linspace(1e-5, 30, 100001); h = x[1] - x[0]; q = x ** -2.; N1, N2 = np.cos(2 * x) * np.exp(-.1 * x), np.sin(x) * np.exp(-.05 * x)
E, dE, J, dJ = (1 + x) * np.exp(-x), -x * np.exp(-x), np.where(x < .02, x ** 3 / 3, x * np.cosh(x) - np.sinh(x)), x * np.sinh(x)
up = lambda v: np.concatenate([[0], np.cumsum((v[1:] + v[:-1]) / 2 * h)]); down = lambda v: up(v)[-1] - up(v)
A1, A2, C1, C2 = up(q * dJ * N1), down(q * dE * N1), up(q * J * N2), down(q * E * N2); chi = x ** 3 * np.exp(-(x - 3) ** 2); dchi = np.gradient(chi, h)
F1, D1, F2, D2 = -(E * A1 + J * A2), -N1 - (dE * A1 + dJ * A2), E * C1 + J * C2, dE * C1 + dJ * C2
weak = abs((q * ((D1 + N1) * dchi + F1 * chi)).sum() * h), abs((q * (D2 * dchi + F2 * chi - N2 * chi)).sum() * h); wrong = abs((q * (D2 * dchi + F2 * chi + N2 * chi)).sum() * h)
print("weak form of the equation: residuals %.1e, %.1e; control with a wrong sign %.1e" % (*weak, wrong)); ok &= max(weak) < 1e-6 and wrong > 1e-4
print("RESULT ALL CHECKS PASSED" if ok else "FAILED"); sys.exit(0 if ok else 1)
