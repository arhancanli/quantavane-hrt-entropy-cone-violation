"""Null reductions of the five-party inequalities 3 to 8 of Table 1 in S. Hernandez-Cuenca, arXiv:1903.09148 (number 8 is Q7 of the paper, number 4 the cyclic one).
For two of the six parties, e and o, keep the terms that separate them and write each with the side that contains e.  Question: is the result a sum of
conditional mutual informations I(i:j|K) with nonnegative coefficients?
Yes: the coefficients are found by linear programming, turned into fractions, and the identity is checked exactly.
No: a vector with whole numbers on the 16 subsets is found for which all I(i:j|K) are >= 0 and the reduction is negative; checked exactly."""
import itertools, sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
TABLE = {3: "ABC ADE BCDE > A BC DE ABCDE", 4: "ABC ABD ACE BDE CDE > AB AC BD CE DE ABCDE", 5: "ABC ABD ABE ACD ACE ADE BCE BDE CDE > AB AC AD BE CE DE BCD ABCE ABDE ACDE",
         6: "3ABC 3ABD ABE ACD 3ACE ADE BCD BCE BDE CDE > 2AB 2AC AD AE BC 2BD 2CE DE 2ABCD 2ABCE ABDE ACDE", 7: "2ABC ABD ABE ACD ADE BCE BDE > AB AC AD BC BE DE ABCD ABCE ABDE",
         8: "AD BC ABE ACE ADE BDE CDE > A B C D AE DE BCE ABDE ACDE"}
def read(s):
    v = {}
    for part, sign in zip(s.split(">"), (1, -1)):
        for t in part.split():
            m = int(t[0]) if t[0].isdigit() else 1; v[frozenset(t.lstrip("0123456789"))] = sign * m
    return v
def reduction(v, e, o):
    r = {}
    for X, c in v.items():
        if (e in X) != (o in X):
            Y = (X if e in X else frozenset("ABCDEO") - X) - {e}; r[Y] = r.get(Y, 0) + c
    return r
def decide(r, rest):
    sets = [frozenset(c) for k in range(5) for c in itertools.combinations(rest, k)]; at = {s: i for i, s in enumerate(sets)}; M = []
    for i, j in itertools.combinations(rest, 2):
        for k in range(3):
            for K in itertools.combinations([p for p in rest if p not in (i, j)], k):
                row = [0] * 16; K = frozenset(K); row[at[K | {i}]] += 1; row[at[K | {j}]] += 1; row[at[K]] -= 1; row[at[K | {i, j}]] -= 1; M.append(row)
    b = [r.get(s, 0) for s in sets]; A = np.array(M, float)
    a = linprog(np.ones(len(M)), A_eq=A.T, b_eq=b, bounds=(0, None), method="highs")
    if a.status == 0:
        x = [Fraction(t).limit_denominator(60) for t in a.x]
        assert min(x) >= 0 and all(sum(x[n] * M[n][i] for n in range(len(M))) == b[i] for i in range(16)); return True
    a = linprog(np.array(b, float), A_ub=-A, b_ub=np.zeros(len(M)), bounds=(-1, 1), method="highs")
    y = [Fraction(t).limit_denominator(60) for t in a.x]
    assert all(sum(row[i] * y[i] for i in range(16)) >= 0 for row in M) and sum(b[i] * y[i] for i in range(16)) < 0; return False
found = {}
for n, s in TABLE.items():
    v = read(s); assert all(sum(c for X, c in v.items() if p in X) == 0 for p in "ABCDE")
    bad = [e + o for e, o in itertools.combinations("ABCDEO", 2) if not decide(reduction(v, e, o), [p for p in "ABCDEO" if p not in (e, o)])]
    found[n] = len(bad); print("number %d: %d of 15 null reductions are not sums of conditional mutual informations %s" % (n, len(bad), " ".join(bad)))
ok = found[3] == found[4] == found[6] == found[7] == 0 and found[5] == 9 and found[8] > 0
print("RESULT ALL CHECKS PASSED" if ok else "FAILED"); sys.exit(0 if ok else 1)
