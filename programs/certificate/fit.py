"""Floating point fit of the trial fields (NOT part of the proof: any numbers it writes are admissible, they only decide how narrow the certified bracket is).
Trial surface: U = U_a + z c^2 H_u, V = V_a + z c^2 H_v; dual fields: stream functions (1 + s cos th) H_q, (1 + s cos th) H_p.
H = Re sum_{m<=M} e^{i m th} rho^m sum_{k<K} A[m][k] c^k,  c = (1-rho^2)/(1+rho^2), s = 2 rho/(1+rho^2).
usage: fit.py NAME h M K out.json      NAME = key of SURF"""
import sys, json, time
import numpy as np
t0 = time.time()
CW, SW = 0.8, 0.6                                   # half-width arccos(4/5) of every bump
POS = {"B": 45, "A": 135, "C": 225, "D": 315}
# (bumps in U, bumps in V); a letter is a position on the circle
SURF = {"CDE": ("B", "D"), "CDEx": ("B", "D"), "CDEt": ("B", "D"), "ABE": ("C", "A"), "ACE": ("B", "A"), "ACDE": ("B", "AD"), "ABDE": ("C", "AD"), "ADE": ("BC", "AD"), "DE": ("BC", "D"), "NCDE": ("B", "C"), "NDE": ("BD", "A"), "NACDE": ("B", "AC"), "NADE": ("BD", "AC")}   # N..: control "nested"; CDEx, CDEt: the trial of CDE with the X (T) part of the correction reduced by 30 %, new dual fields
def W012(x):
    """W, xW', x(xW')' of the bump ((cos th - cw)/(1-cw))^4 centred at th = 0, by the closed form"""
    e1, e0 = CW + 1j * SW, CW - 1j * SW; k = 4
    c = np.array([1.0]);
    for _ in range(k): c = np.convolve(c, [0.5, -CW, 0.5])
    c = c / (1 - CW)**k                              # p(t) = sum c[j+k] t^j
    w = np.arctan2(SW, CW); I = lambda n: 2j * w if n == 0 else (e1**n - e0**n) / n   # int t^(n-1) dt
    g0 = sum(c[j + k] * I(j) for j in range(-k, k + 1)).imag / (2 * np.pi)
    r = np.zeros(2 * k, complex)                    # R = sum r[l+k] x^l, l = -k..k-1
    for j in range(1, k + 1):
        for i in range(j): r[j - 1 - i + k] += c[j + k] * I(i + 1)
        for i in range(1, j + 1): r[-(j + 1 - i) + k] -= c[-j + k] * I(1 - i)
    l = np.arange(-k, k); q, q1 = (x + 1 / x) / 2 - CW, (x - 1 / x) / 2; q2 = q + CW; f = (1 - CW)**-k
    p, p1, p2 = f * q**4, f * 4 * q**3 * q1, f * (12 * q * q * q1 * q1 + 4 * q**3 * q2)
    an = np.angle((e1 - x) / (e0 - x)); an = np.where(an < -0.3, an + 2 * np.pi, an); L = np.log(abs((e1 - x) / (e0 - x))) + 1j * an
    L1 = x / (e0 - x) - x / (e1 - x); L2 = x * e0 / (e0 - x)**2 - x * e1 / (e1 - x)**2
    R = [sum(r[j + k] * float(j)**n * x**float(j) for j in l) for n in range(3)]; u = 1 / (1j * np.pi)
    return -g0 + u * (p * L + R[0]), u * (p1 * L + p * L1 + R[1]), u * (p2 * L + 2 * p1 * L1 + p * L2 + R[2]), g0
class Grid:
    def __init__(s, Nc=36, N=144):
        x, w = np.polynomial.legendre.leggauss(Nc); s.c = ((x + 1) / 2)[:, None]; s.th = 2 * np.pi * (np.arange(N) + .5) / N; s.W = (w / 2)[:, None] / s.c**2 * 2 * np.pi / N
        s.s = np.sqrt((1 - s.c) * (1 + s.c)); s.rho = np.sqrt((1 - s.c) / (1 + s.c)); s.den = 1 + s.s * np.cos(s.th)
    def lift(s, deg):
        W, W1, W2, _ = W012(s.rho * np.exp(1j * (s.th - np.radians(deg)))); c, sn = s.c, s.s; F = W.real + c * W1.real
        return np.stack([c * ((c * W1.real + W2.real) / sn - F * np.cos(s.th) / s.den), -(W1.imag + c * W2.imag) / sn + F * np.sin(s.th) / s.den])
    def basis(s, M, K):
        """fields of the trial basis (part a) and of the dual basis (part b); index list (m, tr, k), Legendre polynomials in 2c-1"""
        c, sn, th = s.c, s.s, s.th; a, b, idx = [], [], []
        for m in range(M + 1):
            for tr in ((0,) if m == 0 else (0, 1)):
                f, df = (np.cos(m * th), -m * np.sin(m * th)) if tr == 0 else (np.sin(m * th), m * np.cos(m * th))
                for k in range(K):
                    P = np.polynomial.legendre.Legendre.basis(k); g = s.rho**m * P(2 * c - 1); H = g * f; Hd = (m * g - sn**2 * s.rho**m * 2 * P.deriv()(2 * c - 1)) * f; Ht = g * df
                    a.append(np.stack([c**2 * (c * Hd / sn - 3 * sn * H - c * c * H * np.cos(th) / s.den), c**2 * (c * Ht / sn + c * H * np.sin(th) / s.den)]))
                    b.append(np.stack([c**2 / sn * (Ht - H * sn * np.sin(th) / s.den), -c**2 / sn * (Hd + H * c * sn * np.cos(th) / s.den)])); idx.append((m, tr, k))
        return np.array(a), np.array(b), idx
def mono(co, idx, M, K):
    A = np.zeros((M + 1, K), complex)
    for v, (m, tr, k) in zip(co, idx):
        p = np.polynomial.legendre.Legendre.basis(k, domain=[0, 1]).convert(kind=np.polynomial.Polynomial).coef; A[m, :len(p)] += v * p * (1 if tr == 0 else -1j)
    return [[[round(z.real * 2**44), round(z.imag * 2**44)] for z in r] for r in A]
def area(g, P, Q, Pa, Qa, rot=None):
    dot = lambda x, y: (x * y).sum(0); p, J, pa = dot(P, Q), P[0] * Q[1] - P[1] * Q[0], dot(Pa, Qa); G = np.sqrt(1 - p - J * J / 4)
    I1 = -pa / 2 * (p + J * J / 4) / (1 + G)**2 - (p - pa + J * J / 4) / (1 + G) - pa / 2 * 0 ; I1 = (G - 1) + pa / 2
    X, T = (Q - P) / 2, (P + Q) / 2; X2, T2, XT = dot(X, X), dot(T, T), dot(X, T)
    rp = ((1 - T2) * X + XT * T) / G - (Qa - Pa) / 2; rq = -((1 + X2) * T - XT * X) / G + (Pa + Qa) / 2
    return G, (g.W * I1).sum(), rp, rq, X2, T2
if __name__ == "__main__":
    name, h, M, K, out = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    g = Grid(); a, b, idx = g.basis(M, K); nb = len(idx); L = {q: g.lift(POS[q]) for q in "ABCD"}; Pa, Qa = (-h * sum(L[q] for q in w) for w in SURF[name])
    sh = a.shape; w = np.sqrt(g.W); aw = (a * w).reshape(nb, -1); nr = np.sqrt((aw**2).sum(1)); q_, r_ = np.linalg.qr((aw / nr[:, None]).T)
    ev, evec = np.linalg.eigh(r_.T @ r_); keep = ev > 1e-13 * ev[-1]; Ki = (evec[:, keep] / ev[keep]) @ evec[:, keep].T
    x = y = np.zeros(nb)
    for it in range(60):
        P, Q = Pa + np.tensordot(x, a, 1), Qa + np.tensordot(y, a, 1); p, J = (P * Q).sum(0), P[0] * Q[1] - P[1] * Q[0]; G = np.sqrt(1 - p - J * J / 4); z = 1 / (2 * G); l1 = G - 1
        gQ = np.stack([(P[0] * l1 + J / 2 * P[1]) * z, (P[1] * l1 - J / 2 * P[0]) * z]); gP = np.stack([(Q[0] * l1 - J / 2 * Q[1]) * z, (Q[1] * l1 + J / 2 * Q[0]) * z])
        pr = lambda F: (Ki @ (2 * (aw @ (F * w).ravel()) / nr)) / nr
        xn, yn = pr(gQ), pr(gP); d = max(abs(np.tensordot(xn - x, a, 1)).max(), abs(np.tensordot(yn - y, a, 1)).max()); x, y = xn, yn
        if d < 1e-10: break
    X_, T_ = (y - x) / 2, (x + y) / 2; X_ = X_ * (0.7 if name[-1] == "x" else 1); T_ = T_ * (0.7 if name[-1] == "t" else 1); x, y = T_ - X_, T_ + X_
    P, Q = Pa + np.tensordot(x, a, 1), Qa + np.tensordot(y, a, 1); G, I1, rp, rq, X2, T2 = area(g, P, Q, Pa, Qa); res = {}
    for key, r, wt in (("q", rq, np.sqrt(1 + X2) / 2), ("p", rp, G**3 / (1 - T2)**2 / 2)):
        ww = np.sqrt(g.W * wt); D = (b * ww).reshape(nb, -1).T; nn = np.sqrt((D**2).sum(0)); co = np.linalg.lstsq(D / nn, (r * ww).ravel(), rcond=1e-11)[0] / nn; res[key] = (co, ((r - np.tensordot(co, b, 1))**2).sum(0) * ww**2)
    Eq, Ep = res["q"][1].sum(), res["p"][1].sum()
    json.dump({"surface": name, "h": h, "M": M, "K": K, "scale": 44, "u": mono(x, idx, M, K), "v": mono(y, idx, M, K), "q": mono(res["q"][0], idx, M, K), "p": mono(res["p"][0], idx, M, K), "float": {"I1": I1, "Eq": Eq, "Ep": Ep}}, open(out, "w"))
    print(f"{name} h {h} M {M} K {K}: I1 {I1:.10e} Eq {Eq:.2e} Ep {Ep:.2e} slope T {np.sqrt(T2.max()):.3f} it {it} last step {d:.0e} max coef {abs(x).max():.1e} {abs(res['p'][0]).max():.1e} time {time.time()-t0:.2f}; max at c-row {res['q'][1].sum(1).argmax()} {g.c[res['q'][1].sum(1).argmax(),0]:.3f}")
