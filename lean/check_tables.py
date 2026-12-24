"""The tables and the lists of regions in HRTStatic.lean are those of programs/contraction_maps.json."""
import json, pathlib, re, sys
here = pathlib.Path(__file__).resolve().parent
src = (here / "HRTStatic.lean").read_text(encoding="utf-8")
maps = json.loads((here.parent / "programs" / "contraction_maps.json").read_text())
ok = True
for key, lr, tab in (("Q_E", "E", "QE"), ("Q7", "7", "7")):
    f = [int(x) for x in re.search(r"def table%s : List ℕ := \[([^\]]*)\]" % tab, src).group(1).split(",")]
    side = lambda s: [m.replace(", ", "") for m in re.findall(r"\{([A-E, ]+)\}", re.search(r"def %s%s : Fin \d+ → Finset Party := (!\[.*\])" % (s, lr), src).group(1))]
    good = f == maps[key]["f"] and side("L") == maps[key]["L"] and side("R") == maps[key]["R"]
    print(key, len(f), "entries:", "same" if good else "DIFFERENT")
    ok &= good
print("RESULT", "ALL CHECKS PASSED" if ok else "FAILED")
sys.exit(0 if ok else 1)
