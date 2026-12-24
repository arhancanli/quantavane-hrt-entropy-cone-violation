"""all trials/*.json -> trials/*.txt for ballcert: Gauss nodes (2, 4, .., 10 points, correct to 1e-16, from ball arithmetic), then integer coefficients times 2^-scale"""
import glob, json
from flint import arb, ctx
ctx.prec = 100
G = []
for n in (2, 4, 6, 8, 10):
    for k in range(n // 2): x, w = arb.legendre_p_root(n, k, True); G.append(f"{float(x.mid()):.17g} {float(w.mid()):.17g}")
for p in sorted(glob.glob("trials/*.json")):
    d = json.load(open(p)); open(p[:-4] + "txt", "w").write("\n".join([f"{d['M']} {d['K']} {d['scale']}"] + G + [f"{a} {b}" for q in "uvqp" for r in d[q] for a, b in r]) + "\n")
