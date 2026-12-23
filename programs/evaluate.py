"""Reads the output lines of the programs S and F in output/, forms Q_E for every layout, h, eta and grid, and prints the values of the table of the paper.

Code of a curve: bits p1 p2 q1 q2.  p1 (p2) = 1: B (C) is not in the region; q1 (q2) = 1: A (D) is in the region.  E is always in the region.
Q_E = ABE + ACE + ADE + BDE + CDE - ABDE - ACDE - BCE - AE - DE.
Checks: the listed strictly spacelike cases violate the inequality by more than ten times the estimated error in every solver that has them; S and F agree
within their errors; the control cases do not violate it; strong subadditivity holds in all pairs of regions on the layout square with eta > 0."""
import collections, glob, itertools, sys
import numpy as np
Q = {"0110": 1, "1010": 1, "1111": 1, "0101": 1, "1001": 1, "0111": -1, "1011": -1, "0000": -1, "1110": -1, "1101": -1}
NAMES = {"0110": "ABE", "1010": "ACE", "1111": "ADE", "0101": "BDE", "1001": "CDE", "0111": "ABDE", "1011": "ACDE", "0000": "BCE", "1110": "AE", "1101": "DE"}
MIRROR = {"0110": "1001", "1010": "0101", "0111": "1011", "1110": "1101", "0010": "0001", "1000": "0100"}
C4 = {"square": 8.840248e-5, "near": 1.685024e-5, "nested": -3.915847e-4}
data = collections.defaultdict(dict)
for name in sorted(glob.glob("output/*.txt")):
    for line in open(name):
        w = line.split()
        if line.startswith("AREA"):
            data[w[1], w[2], float(w[3]), float(w[4]), w[6]][w[5]] = float(w[7])
ok, value, runs, least = True, {}, collections.defaultdict(list), 9
for key, A in sorted(data.items()):
    if key[1] == "near":                      # symmetric under y -> -y: complete the mirror curves
        for a, b in list(MIRROR.items()) + [(b, a) for a, b in MIRROR.items()]:
            if a in A: A.setdefault(b, A[a])
    if set(Q) <= set(A):
        runs[key[:4]].append((key[4], sum(c * A[k] for k, c in Q.items())))
    if len(A) == 16 and key[0] == "S" and key[1] == "square" and 0 < key[3] and key[4] == "g3":
        region = {frozenset(n for n, on in zip("BCAD", (k[0] == "0", k[1] == "0", k[2] == "1", k[3] == "1")) if on): v for k, v in A.items()}
        worst = min(region[X] + region[Y] - region[X | Y] - region[X & Y] for X, Y in itertools.combinations(region, 2) if not (X <= Y or Y <= X))
        print("strong subadditivity, S %s h %.2f eta %.0e grid %s: least value %+.3e" % (key[1:5] + (worst,))); least = min(least, worst)
for key, rows in sorted(runs.items()):
    q = [v for _, v in rows]; change = abs(q[-1] - q[-2])
    error = max(change, 2e-11) if key[0] == "S" else change          # rounding in S is larger than the last change
    if key[0] == "F":                                                # error falls 10 to 16-fold with every grid: extrapolate, keep the last change as error
        r = (q[-2] - q[-3]) / (q[-1] - q[-2]); q[-1] += (q[-1] - q[-2]) / (r - 1)
    value[key] = q[-1], error
    print("Q %s %-6s h %.2f eta %-7.0e grids %s: 4G Q_E = %+.6e +- %.1e   %s" % (key + (",".join(g for g, _ in rows), q[-1], error, "negative" if q[-1] < -10 * error else "positive" if q[-1] > 10 * error else "not decided")))
bad = [("S", "square", .3, 1e-5), ("S", "square", .3, 2e-5), ("F", "square", .3, 2e-5), ("S", "square", .45, 1e-5), ("S", "square", .45, 2e-5), ("F", "square", .45, 2e-5), ("S", "near", .2, 4e-9), ("F", "near", .2, 4e-9)]
good = [("S", "square", .3, 2e-4), ("S", "square", .45, 2e-4), ("S", "square", .3, 1.), ("S", "square", .45, 1.), ("S", "nested", .3, 0.), ("F", "nested", .3, 0.)]
ok &= all(value[k][0] < -10 * value[k][1] for k in bad) and all(value[k][0] > 10 * value[k][1] for k in good) and least > 0
both = [k[1:] for k in value if k[0] == "S" and ("F",) + k[1:] in value]
for k in both:
    (s, es), (f, ef) = value[("S",) + k], value[("F",) + k]
    ok &= abs(s - f) < es + ef
print("S and F agree within their errors in %d cases" % len(both))
for p, lay, hs in (("S", "square", (.15, .3, .45)), ("F", "square", (.15, .3, .45)), ("S", "near", (.1, .2)), ("F", "near", (.1, .2, .3))):
    x = np.array(hs) ** 2; y = np.array([value[p, lay, h, 0.][0] / h ** 4 for h in hs]); lim = np.linalg.solve(np.vander(x, increasing=True), y)[0]
    print("limit h -> 0 of 4G Q_E/h^4 at eta = 0, %s %s: %.5e, formula -c4 = %.5e" % (p, lay, lim, -C4[lay])); ok &= abs(lim / C4[lay] + 1) < 2e-3
A = data["S", "square", .3, 2e-5, "g3"]
print("S square h 0.3 eta 2e-5, finite parts of the ten areas: " + ", ".join("%s %.12f" % (n, A[k]) for k, n in NAMES.items()))
print("RESULT ALL CHECKS PASSED" if ok else "FAILED"); sys.exit(0 if ok else 1)
