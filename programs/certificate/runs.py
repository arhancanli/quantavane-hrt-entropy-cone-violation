"""names of the areas, weights 'uB uC uA uD vA vD vB vC' (1 = -h f, e = -eta h f), and the driver.
usage: runs.py arb|ball NAME:ETA ... [procs=4]        prints one AREA line per run and one last RESULT line"""
import math, re, subprocess, sys
CODE = {"CDE": "1 0 e 0 0 1 0 e", "ABE": "0 1 0 e 1 0 e 0", "ACE": "1 0 0 e 1 0 0 e", "ACDE": "1 0 0 0 1 1 0 e", "ABDE": "0 1 0 0 1 1 e 0", "ADE": "1 1 0 0 1 1 0 0", "BCE": "0 0 e e 0 0 e e", "CDEx": "1 0 0 0 0 1 0 0", "CDEt": "1 0 0 0 0 1 0 0",
        "NCDE": "1 0 0 0 0 0 0 1", "NDE": "1 0 0 1 1 0 0 0", "NACDE": "1 0 0 0 1 0 0 1", "NADE": "1 0 0 1 1 0 0 1"}
LINE = re.compile(r"I (\S+) \+- (\S+) Eq <= (\S+) Ep <= (\S+) sup\|dT\| <= (\S+) sup\|1-G\^2\| <= (\S+) t\* <= (\S+)$")
def valid(s):
    """the seven numbers of an area line if every bound is finite and usable, else None"""
    m = LINE.match(s); v = [float(x) for x in m.groups()] if m else [math.nan]
    return v if len(v) == 7 and all(math.isfinite(x) for x in v) and 0 <= max(v[1:4]) < 1e-6 and max(v[4:6]) < 0.99 and v[6] < 0.9 else None
H = "3/10"; ETA = "1/50000"
ALL = [f"{n}:{e}" for n in ("CDE", "ABE", "ACE", "ACDE", "ABDE") for e in ("0", ETA)] + ["ADE:0", f"BCE:{ETA}"] + [f"{n}:0" for n in ("NCDE", "NDE", "NACDE", "NADE", "CDEx", "CDEt")]
if __name__ == "__main__":
    prog = sys.argv[1]; todo = [a for a in sys.argv[2:] if ":" in a] or ALL; np_ = next((a[6:] for a in sys.argv if a.startswith("procs=")), "4"); ok = 0
    for a in todo:
        n, e = a.split(":")
        if prog == "arb": cmd = [sys.executable, "-I", "cert_arb.py", f"trials/{n}.json", H, e, CODE[n], np_, "3e-9"]
        else: cmd = ["./ballcert", f"trials/{n}.txt", "0.3", "0" if e == "0" else "0.00002"] + CODE[n].split() + ["3e-9"]
        r = subprocess.run(cmd, capture_output=True, text=True); out = r.stdout.strip().split("\n"); last = out[-1] if out else ""
        print("#", " | ".join(out[:-1]), r.stderr.strip()[-300:], flush=True)
        if r.returncode == 0 and last.startswith("RESULT I ") and valid(last[7:]): ok += 1; print("AREA", prog, n, e, last[7:], flush=True)
        else: print("AREA-FAILED", prog, n, e, last, flush=True)
    print(f"RESULT areas {prog}: {ok} of {len(todo)} certified" if ok == len(todo) else f"FAILED areas {prog}: only {ok} of {len(todo)} have finite bounds"); sys.exit(0 if ok == len(todo) else 1)
