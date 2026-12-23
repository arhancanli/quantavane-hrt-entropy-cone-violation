"""Finite check behind Proposition 3: contraction maps for Q7 (128 entries) and for its reduced form Q_E (32 entries), read from contraction_maps.json.
Checked are the values at the end points and the distances for ALL pairs of strings, in whole numbers.  Then: Q7 = Q_E - I(A:D) - I(B:C), the table q of the paper,
and minimum cuts of random graphs.  Controls: two altered maps and a wrong inequality, which must be rejected.  Needs Python 3.9 only."""
import itertools, json, random, sys
SIDES = {"Q7": ("AD BC ABE ACE ADE BDE CDE".split(), "ABDE ACDE BCE AE DE A B C D".split()), "Q_E": ("ABE ACE ADE BDE CDE".split(), "ABDE ACDE BCE AE DE".split())}
weight = [bin(i).count("1") for i in range(512)]
bits = lambda sets, p: sum((p in s) << i for i, s in enumerate(sets))
def is_contraction(L, R, f):
    return (len(f) == 1 << len(L) and all(f[bits(L, p)] == bits(R, p) for p in "ABCDEO")
            and all(weight[f[a] ^ f[b]] <= weight[a ^ b] for a in range(len(f)) for b in range(a)))
def vector(L, R, extra=()):
    v = {}
    for s, c in [(s, 1) for s in L] + [(s, -1) for s in R] + list(extra):
        v[s] = v.get(s, 0) + c
    return {s: c for s, c in v.items() if c}
ok, maps = True, json.load(open("contraction_maps.json"))
for name, (L, R) in SIDES.items():
    f = maps[name]["f"]; good = maps[name]["L"] == L and maps[name]["R"] == R and is_contraction(L, R, f)
    wrong = list(f); wrong[1] ^= 1 << (len(R) - 1)
    print(name, "contraction map with %d entries, all pairs:" % len(f), "correct" if good else "WRONG", "| control, one bit changed:", "accepted" if is_contraction(L, R, wrong) else "rejected")
    ok &= good and not is_contraction(L, R, wrong)
print("Q_E map:", *maps["Q_E"]["f"])
L, R = SIDES["Q_E"]
same = vector(L, R, [("AD", 1), ("BC", 1), ("A", -1), ("D", -1), ("B", -1), ("C", -1)]) == vector(*SIDES["Q7"])
q = {"".join(m) or "1": sum(c for s, c in vector(L, R).items() if set(m) <= set(s)) for r in range(5) for m in itertools.combinations("ABCD", r)}
print("Q7 = Q_E - I(A:D) - I(B:C):", same, "| products with q not 0:", {k: v for k, v in q.items() if v})
ok &= same and {k: v for k, v in q.items() if v} == {"AD": -1, "BC": -1, "ABD": -1, "ACD": -1}
def cut(w, n, X):                     # minimum cut by enumeration; vertices 0..5 are A..E, O
    s0 = sum(1 << "ABCDEO".index(p) for p in X); best = None
    for m in range(1 << (n - 6)):
        s = s0 | m << 6; c = sum(x for (a, b), x in w.items() if (s >> a ^ s >> b) & 1)
        best = c if best is None or c < best else best
    return best
random.seed(7); least = {"Q7": 10 ** 9, "Q_E": 10 ** 9, "wrong inequality": 10 ** 9}; bad = vector(L, ["ABDE", "ACDE", "ABCE", "AE", "DE"])
for _ in range(1500):
    n = 6 + random.randint(1, 3); w = {e: random.randint(1, 5) for e in itertools.combinations(range(n), 2) if e[1] > 5 and random.random() < .6}
    S = {X: cut(w, n, X) for X in set(L) | set(R) | set(SIDES["Q7"][0]) | set(SIDES["Q7"][1]) | {"ABCE"}}
    for name, v in (("Q7", vector(*SIDES["Q7"])), ("Q_E", vector(L, R)), ("wrong inequality", bad)):
        least[name] = min(least[name], sum(c * S[X] for X, c in v.items()))
print("least values on 1500 random graphs:", least, "(the wrong inequality, BCE replaced by ABCE, must become negative)")
ok &= least["Q7"] >= 0 and least["Q_E"] >= 0 and least["wrong inequality"] < 0
print("RESULT ALL CHECKS PASSED" if ok else "FAILED"); sys.exit(0 if ok else 1)
