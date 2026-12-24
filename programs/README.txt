Programs for "Holographic entropies of regions near a null plane violate a static entropy inequality".
Python 3.9 or newer, numpy, scipy; python-flint for coefficient.py.  Run from this folder:  ./run_and_check.sh python3 PROGRAM [arguments]

static_inequality.py                               contraction maps (contraction_maps.json), all pairs, exact; under 2 s
coefficient.py                                     K(0), c4, c2 in ball arithmetic; closed form of K; c4 of the layouts; under 2 s
theorem1_constants.py                              constants of the proof of Theorem 1; about 2 s
existence_constants.py                             constants of the existence proof, delta_1 >= 3.8e-4; under 2 s
null_reductions.py                                 null reductions of six five-party inequalities; under 2 s
evaluate.py                                        table of the paper from output/*.txt; under 2 s
extremal_global.py controls | orders | table       solver T; "table quick" takes under 2 s, "table" some seconds
extremal_hemisphere.py controls g1,g2              solver S
extremal_hemisphere.py areas LAYOUT h eta GRIDS    LAYOUT = square, near, nested (layouts.json); grids g0 ... g4, the last two take minutes
extremal_half_plane.py controls 4,8,16             solver F
extremal_half_plane.py areas LAYOUT h eta GRIDS    grids f0 ... f3, the last one takes minutes

certificate/    proof of Theorem 12 (Section 10 of the paper).  Run from that folder.  python-flint; numpy for the controls and the fit; a C++17 compiler for ballcert.cpp
  python3 combine.py both output/areas_arb.txt output/areas_ball.txt      the bounds for Q_E and all checks, from the printed lines; under 1 s
  g++ -O3 -std=c++17 -ffp-contract=off -o ballcert ballcert.cpp           do not use -ffast-math
  python3 runs.py ball > lines_ball.txt                                   18 areas in double precision discs; about 1 minute
  python3 runs.py arb procs=4 > lines_arb.txt                             18 areas in ball arithmetic; about 2 hours with 4 processes; single areas: runs.py arb CDE:1/50000 ...
  python3 combine.py both lines_arb.txt lines_ball.txt                    last line "RESULT both: CERTIFIED ..." only if all 40 checks hold, otherwise "FAILED" and exit code 1
  python3 point_control.py ./ballcert                                     both programs against the definitions, curl and divergence of the fields; some seconds
  g++ ... -DOLD_DUAL -o ballcert_old ballcert.cpp; python3 point_control.py ./ballcert_old old      a wrong dual field, which every test must reject
  trials/*.json   coefficients of the trial fields (integers times 2^-44); fit.py made them in floating point (not part of the proof); export.py writes the .txt files for ballcert
  output/         lines printed by both programs on 24 December 2026 (ubuntu-24.04).  certificate.yml makes them again; on the same system
                  the AREA lines are equal to the last digit.
  Names in the programs and in the paper: h = delta, G = rho, dX = p, dT = q, rho_q = r_q, rho_p = r_p, c = 1/s, s = (1 - 1/s^2)^(1/2), rho = the radius in the disc,
  xi = the point of the disc, H_u, H_v, H_q, H_p as in Section 10.1.  Areas: name:eta; CDEx, CDEt = CDE with a trial surface moved in X or T; N... = the nested order.

output/  lines printed by solvers S and F on a Linux machine (ubuntu-24.04), used by evaluate.py.  Since then only comments, file names and the last line of
         the two programs were changed.
