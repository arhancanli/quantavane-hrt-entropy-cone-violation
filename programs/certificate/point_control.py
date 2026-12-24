"""Controls from the definitions only.
1. At fixed points the three densities of BOTH programs are compared with a computation from the definitions in Section 10.1 of the paper: U_a, V_a by quadrature of the kernel (2/pi) z^3/(z^2+(y-y')^2)^2 against p,
   every gradient by sixth order differences in (z,y), rot psi = (-psi_y, psi_z) in the order (z,y), G^2 = (1+|p|^2)(1-|q|^2) + (p.q)^2.  The closed formula for U_a, V_a and the formulas for the gradients in the disc, which both programs use, are not used here.
2. ./ballcert ... control: the fields that must be gradients have no curl, the fluxes no divergence.
usage: point_control.py ./ballcert          both must pass
       point_control.py ./ballcert_old old  a wrong dual field (c^2 H cos/N for c H cos/N) in both programs: every test must REJECT it"""
import sys, json, subprocess, os; sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fractions import Fraction
from flint import arb, acb
import cert_arb as ca
from runs import CODE, ETA
exe, old = sys.argv[1], len(sys.argv) > 2
if old: ca.dual = lambda z, H, D, T: (T - H * z.st * z.dn, -(D + H * z.c * z.c * z.ct * z.dn))
gx, gw = np.polynomial.legendre.leggauss(200); w0 = np.arctan2(3, 4); h = .3; CEN = (45, 225, 135, 315)
def Ub(cen, z, y): t = np.radians(cen) + w0 * gx; yy = np.tan(t / 2); f = (5 * np.cos(w0 * gx) - 4)**4; return 2 / np.pi * z**3 * np.sum(gw * w0 * f / (1 + np.cos(t))**2 / (z * z + (y - yy)**2)**2)
def gr(f, z, y):
    r = np.zeros(2); q = 2e-3 * z
    for i in (0, 1): g = (lambda t: f(z + t, y)) if i == 0 else (lambda t: f(z, y + t)); r[i] = (45 * (g(q) - g(-q)) - 9 * (g(2 * q) - g(-2 * q)) + (g(3 * q) - g(-3 * q))) / (60 * q)
    return r
cc = lambda z, y: 2 * z / (1 + z * z + y * y); PTS = [(.4, .3), (.7, -1.0), (.85, 2.4), (.9, .8), (.93, -2.9)]; bad = []; n_ok = 0; worst = [0, 0, 0]
for name, eta in (("CDE", ETA), ("ABDE", ETA), ("ADE", "0"), ("NDE", "0")):
    d = json.load(open(f"trials/{name}.json")); M, K = d["M"], d["K"]; A = {k: np.array([[a + 1j * b for a, b in r] for r in d[k]]) / 2.0**d["scale"] for k in "uvqp"}; S = ca.Surface(f"trials/{name}.json", Fraction(3, 10), Fraction(eta), CODE[name]); e = float(Fraction(eta))
    wt = [{"0": 0, "1": 1, "e": e}[c] for c in CODE[name].split()]; wu, wv = wt[:4], [wt[6], wt[7], wt[4], wt[5]]; ua, va = ((lambda z, y, w=w: -h * sum(a * Ub(t, z, y) for a, t in zip(w, CEN) if a)) for w in (wu, wv))
    def Hf(k, z, y): x = (1j - y - 1j * z) / (1j + y + 1j * z); return ((x**np.arange(M + 1)) @ A[k] @ (cc(z, y)**np.arange(K))).real
    r = subprocess.run([exe, f"trials/{name}.txt", "0.3", "0" if eta == "0" else "0.00002", *CODE[name].split(), "point", *(repr(float(v)) for rho, th in PTS for v in (np.arctan2(1 - rho * rho, 2 * rho), th))], capture_output=True, text=True).stdout.split("\n"); ball = [[float(v) for v in l.split()[1:]] for l in r if l.startswith("POINT")]
    for (rho, th), bl in zip(PTS, ball):
        x = rho * np.exp(1j * th); zt = 1j * (1 - x) / (1 + x); y, z = zt.real, zt.imag; a, b = gr(ua, z, y), gr(va, z, y); fu, fv = (gr(lambda z, y: z * cc(z, y)**2 * Hf(k, z, y), z, y) for k in "uv"); P, Q = a + fu, b + fv; p, q = (Q - P) / 2, (P + Q) / 2
        G = np.sqrt((1 + p @ p) * (1 - q @ q) + (p @ q)**2); Gq = -((1 + p @ p) * q - (p @ q) * p) / G; Gp = ((1 - q @ q) * p + (p @ q) * q) / G
        def rot(k): g = gr(lambda z, y: cc(z, y) / z * Hf(k, z, y), z, y); return z * z * np.array([-g[1], g[0]])
        rq, rp = Gq + (a + b) / 2 - rot("q"), Gp - (b - a) / 2 - rot("p"); own = [G - 1 + P @ Q / 2 - fu @ fv / 2, (1 + p @ p / 2) / 2 * (rq @ rq), G**3 / (1 - q @ q)**2 * (rp @ rp)]
        X = acb(x.real, x.imag); jets = {k: (ca.Jet(X / ca.ROT[k], 1e-6, 1e-6),) * 2 for k in S.used}; pt = ca.Point(acb(rho), (ca.I * arb(th)).exp(), True); o, _ = ca.density(S, pt, jets, S.rows(pt.c)); jac = 4 * rho / (1 - rho * rho)**2; ar = [float(v.real.mid()) / jac for v in o]
        for prog, v in (("arb", ar), ("ball", bl)):
            for k in range(3):
                if k == 0: rel = abs(v[0] - own[0]) / (abs(own[0]) + 1e-9)                           # I density: 1e-9 absolute is the noise of the differences
                else: rel = abs(np.sqrt(v[k]) - np.sqrt(own[k])) / (np.sqrt(own[k]) + 1e-8)          # the residuals themselves
                worst[k] = max(worst[k], rel)
                if rel > (1e-5 if k == 0 else 1e-3): bad.append((prog, name, k))
                else: n_ok += 1
rej = {(p, k) for p, _, k in bad}; print(f"definitions: {n_ok} values agree, {len(bad)} differ; largest relative difference I {worst[0]:.1e}, |rho_q| {worst[1]:.1e}, |rho_p| {worst[2]:.1e}; differing (program, 1 = E_q, 2 = E_p): {sorted(rej)}")
div = []
for name, eta in (("CDE", "0.00002"), ("ABDE", "0.00002"), ("ADE", "0"), ("NADE", "0")): r = subprocess.run([exe, f"trials/{name}.txt", "0.3", eta, *CODE[name].split(), "control"], capture_output=True, text=True); div.append(r.returncode); print(name, r.stdout.strip().replace("\n", " | "))
if not old: good = not bad and n_ok == 120 and div == [0] * 4
else: good = rej == {(p, k) for p in ("arb", "ball") for k in (1, 2)} and div == [1] * 4
print(("RESULT controls: " + ("the wrong dual field is rejected by every test in both programs" if old else "both programs agree with the definitions, fluxes free of divergence")) if good else "FAILED controls"); sys.exit(0 if good else 1)
