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

output/  lines printed by solvers S and F on a Linux machine (ubuntu-24.04), used by evaluate.py.  Since then only comments, file names and the last line of
         the two programs were changed.
