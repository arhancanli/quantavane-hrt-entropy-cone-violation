"""usage: combine.py arb|ball|both files...     Q_E from the AREA lines, outward rounding (Arb).  S in [quadratic + I - d - E_p, quadratic + I + d + E_q].
Quadratic parts add up to 4 eta gamma in Q_E, gamma = (3/pi) h^2 [bc], [bc] = double integral of f f' / (16 sin^4((th-th')/2)), and to 0 in every control.
'both': the enclosures of F0 by the two programs must overlap area by area, and the weaker bound is printed.  A line RESULT appears only if every check holds."""
import sys, re, math
from flint import arb, ctx
from runs import ETA, valid, ALL
ctx.prec = 80; mode = sys.argv[1]; progs = ("arb", "ball") if mode == "both" else (mode,); S = {p: {} for p in progs}; F = {p: {} for p in progs}
for f in sys.argv[2:]:
    for l in open(f):
        m = re.match(r"AREA (arb|ball) (\w+) (\S+) (I (\S+) \+- (\S+) Eq <= (\S+) Ep <= (\S+) .*)$", l.strip())
        if m and m[1] in S and valid(m[4]):                                     # printed: d with 3 digits, E_q, E_p with 5 digits, to nearest; the factors undo the rounding
            key = (m[2], m[3]); I, d = arb(m[5]), arb(m[6]) * arb("1.006") + arb("1e-17"); assert key not in S[m[1]], l
            S[m[1]][key] = (I - d - arb(m[8]) * arb("1.002"), I + d + arb(m[7]) * arb("1.002")); F[m[1]][key] = (I - d, I + d, arb(m[7]) * arb("1.002"), arb(m[8]) * arb("1.002"))
missing = [f"{p}:{a}" for p in progs for a in ALL if tuple(a.split(":")) not in S[p]]
if missing: print(f"FAILED {mode}: no usable bounds for {' '.join(missing)}"); sys.exit(1)
def bc(n=240):                                                                  # lower and upper Riemann sums; f is even and decreasing, the kernel increases with |x - y|
    w = (arb(3) / 4).atan(); D = 2 * w / n; f = [(5 * (w * abs(2 * i - n) / n).cos() - 4)**4 for i in range(n + 1)]; f[0] = f[n] = arb(0); lo = [f[i] if 2 * i < n else f[i + 1] for i in range(n)]; hi = [f[i + 1] if 2 * i < n else f[i] for i in range(n)]
    K = [1 / (16 * (D * k / 2).cos()**4) for k in range(n + 1)]; a, b = (sum((x[i] * sum((x[j] * K[max(0, abs(i - j) + s)] for j in range(n)), arb(0)) for i in range(n)), arb(0)) for x, s in ((lo, -1), (hi, 1))); return a * D * D, b * D * D
fl = lambda x, u: math.floor(float((x * 10**u).lower()) - 1e-6); ce = lambda x, u: math.ceil(float((x * 10**u).upper()) + 1e-6)          # outward, in units 10^-u
iv = lambda l, u: f"[{fl(l, 10) / 1000:.3f}, {ce(u, 10) / 1000:.3f}]e-7"
blo, bup = bc(); g = lambda b: 4 * arb(1) / 50000 * 3 / arb.pi() * arb(9) / 100 * b; QE = [("CDE", 1), ("ABE", 1), ("ACE", 2), ("ACDE", -2), ("ABDE", -2), ("ADE", 1)]; good = []; ends = []
for p in progs:
    def comb(terms, e):
        lo = up = arb(0)
        for n, c in terms: a, b = S[p][n, "0" if n == "ADE" else e]; lo += c * (a if c > 0 else b); up += c * (b if c > 0 else a)
        return lo, up
    def check(ok, text): good.append(bool(ok)); print(f"{p:4s} {'ok ' if ok else 'BAD'} {text}")
    l, u = comb(QE, "0"); check(u < 0, f"Q_E at eta = 0 (null limit) in {iv(l, u)}")
    l, u = comb(QE + [("BCE", -1)], ETA); l += g(blo); u += g(bup); check(u < 0, f"Q_E at eta = 1/50000 in {iv(l, u)}, quadratic part in {iv(g(blo), g(bup))}"); ends.append((fl(l, 10), ce(u, 10)))
    l, u = comb([("ACE", 2), ("NCDE", 2), ("NDE", -2), ("NACDE", -2), ("NADE", 1)], "0"); check(l > 0, f"control nested, must be positive: {iv(l, u)}")
    for a, b in (("CDE", "ABE"), ("CDE", "ACE"), ("ACDE", "ABDE")):
        for e in ("0", ETA): l, u = comb([(a, 1), (b, -1)], e); check(l <= 0 <= u, f"control rotation S({a}) - S({b}) = 0 at eta {e}: {iv(l, u)}")
    c, x, t = (F[p][n, "0"] for n in ("CDE", "CDEx", "CDEt"))                  # directions: moving X raises F0 (E_p must cover it), moving T lowers F0 (E_q must cover it); E_p, E_q exchanged would fail
    check(x[0] - c[1] > arb("1e-8") and x[0] - x[3] <= c[1] + c[2] and not x[0] - x[2] <= c[1] + c[2], f"control X moved: F0 rises by {float((x[0] - c[0]).mid()):.2e}, E_p {float(x[3].mid()):.2e} covers it, E_q {float(x[2].mid()):.2e} would not")
    check(c[0] - t[1] > arb("1e-8") and t[1] + t[2] >= c[0] - c[3] and not t[1] + t[3] >= c[0] - c[3], f"control T moved: F0 falls by {float((c[0] - t[0]).mid()):.2e}, E_q {float(t[2].mid()):.2e} covers it, E_p {float(t[3].mid()):.2e} would not")
if mode == "both":
    for a in ALL: k = tuple(a.split(":")); x, y = F["arb"][k], F["ball"][k]; ok = x[0] <= y[1] and y[0] <= x[1]; good.append(bool(ok)); print("ok " if ok else "BAD", f"programs overlap on {a}, distance of the centres {abs(float(((x[0] + x[1] - y[0] - y[1]) / 2).mid())):.1e}")
lo, up = min(e[0] for e in ends), max(e[1] for e in ends)
print(f"RESULT {mode}: CERTIFIED {lo / 1000:.3f}e-7 <= 4G Q_E <= {up / 1000:.3f}e-7 < 0 (maximin form) for h = 3/10, eta = 1/50000; {len(good)} checks hold" if all(good) and up < 0 else f"FAILED {mode}: {good.count(False)} checks do not hold"); sys.exit(0 if all(good) and up < 0 else 1)
