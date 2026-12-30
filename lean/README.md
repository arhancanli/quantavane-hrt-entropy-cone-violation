# Lean proofs

Formal proofs of parts of the paper in Lean 4.35.0 with Mathlib (commit 56a005855ea17e0b0958f73ec801ae140b0a1679).
Numbers of equations and statements are those of the paper. The files contain no `sorry`, no `native_decide` and no added axiom.
`HRTAxioms.lean` prints 15 of the main statements, and the axioms used by 56 theorems, among them all in the table except `hats_interlaced`, which `c4_hats_pos` uses. They are the three standard ones: `propext`,
`Classical.choice`, `Quot.sound`.

**Theorems 1, 2 and 12 are not formalized.** Formalized are the static side (the inequality for minimum cuts, and what its
failure means), the algebra of the mechanism, and the sign of the coefficient c4 with its lower bound. The link between c4 and
the areas of extremal surfaces is not formalized.

## Statements

Entropies are in units with 4G_N = 1.

| Paper | Lean name (file) | What is assumed |
| --- | --- | --- |
| Proposition 5, method: a contraction map proves the inequality for minimum cuts | `Network.sum_S_le_of_contraction` (HRTNetwork) | nothing beyond the contraction property and the values at the end points; any finite graph with real weights >= 0; coefficients on the smaller side >= 0 |
| Proposition 5, inequality (1), graphs | `QE_nonneg` (HRTStatic) | nothing |
| Proposition 5, inequality (2), graphs | `Q7_nonneg` (HRTStatic) | nothing |
| Corollary 4, graphs | `not_minCut_of_QE_neg` (HRTStatic) | the number Q_E of the given vector is negative |
| Corollary 4, cone | `not_mem_cone_of_QE_neg` (HRTStatic) | the same; the cone is the closed convex hull of all vectors of minimum cuts of graphs |
| Corollary 3, without its limits | `Q7_neg_of_QE_neg` (HRTStatic) | subadditivity for A, D and for B, C (since version 1.3 the paper proves it for the maximin form; that proof is not formalized) |
| Identity (6) and table (9) | `QE_eq`, `Q7_eq`, `q_table` (HRTStatic) | nothing |
| Section 1.3, the mechanism | `QE_neg_iff`, `QE_eq_neg_polar`, `not_minCut_of_superadditive` (HRTMechanism) | I(A:D\|BE) = N(u_C), I(A:D\|CE) = N(u_B), I(A:D\|E) = N(u_B + u_C), I(B:C\|E) = 0 for a quadratic form N |
| Form (5), mixed term | `shearForm_add`, `shearForm_superadditive` (HRTMechanism) | integrability; that (5) is the second order change of an area is not proved |
| Section 6, the first two transforms, in the inverse form | `F_eq`, `G_eq` (HRTFourier) | nothing |
| Section 6, K > 0, and K grows with abs(sin phi) | `K_pos`, `K_mono` (HRTFourier) | cos(phi) is not 0 |
| Section 6, K(0) = pi (11 ln 2 - 91/12) | `K_zero` (HRTValue) | nothing |
| From (25) to (26), geodesic coordinates | `kernelJ_eq`, `kernelJ_lower` (HRTGeodesic) | B < A < C < D |
| From (22) to (25), the shear form of c4 | `green_point` (HRTGreen), `c4_eq_c4J` (HRTMain) | bumps as in the next line |
| Eq. (4), c4 >= (12/pi^3)(132 ln 2 - 91) [bc][ad] > 0 | `c4_lower`, `c4_lower_of_contDiff` (HRTMain) | a, b, c, d nonnegative, not zero, continuous (or C^3 as in the paper), with compact supports in the order B, A, C, D. c4 is DEFINED by the integral (22) |
| An example of such bumps | `hats_interlaced`, `c4_hats_pos` (HRTExample) | nothing. For the C^3 form the bumps (8) of the paper are an example: (1 - s^2)^4 has zeros of order four, and the supports are [-7.2,-4.8], [-1.2,-0.8], [0.8,1.2], [4.8,7.2] |
| The sentence after Theorem 2: Q_E < 0 for small delta and 0 < eta < (c4/c2) delta^2 / 2 | `violation_of_expansion_c4` (HRTMain) | Q is any function of delta and eta; assumed is the expansion (3) for it, with c4 = (22) and c2 = (6/pi)([bc] + [ad]) |

## What is not formalized

- Theorem 1, Theorem 2 and Theorem 12, so in particular the violation for extremal surfaces in AdS4.
- The existence, uniqueness and regularity of the extremal surfaces, the maximin form and the extremal form of the HRT formula.
- The expansion (3) of the areas and its error bounds. In `violation_of_expansion_c4` it is a hypothesis. So c4 is here the number (22),
  and nothing in these files says that it is a coefficient in the expansion of an area.
- The focusing equation and I(B:C|E) = 0 on the null plane.
- Proposition 5 and Corollary 4 for minimal surfaces in a Riemannian slice. Only graphs are treated.
- Section 5: the reduction of the ten areas to c4 and c2, so also eq. (16) and c2 as a coefficient. In `violation_of_expansion_c4` the number (6/pi)([bc] + [ad]) is put in by hand.
- The formulas (27) and (28) for K at a general angle. Only K(0), K > 0 and the growth with abs(sin phi) are proved.
- That phi is the crossing angle minus a right angle, and that Q is the hyperbolic sine of a distance. `kernelJ_eq` gives an angle phi with an explicit abs(cos phi).
- The closed form (29), the numerical sections, and the enclosure behind Theorem 12.

## Definitions to compare with the paper

`Network`, `Network.cut`, `Network.IsCut`, `Network.S` (graphs and minimum cuts), `QE`, `Q7` (the two combinations), `F`, `G`, `K` (eq. (26), with
e = (1, 0) and e' = (sin phi, cos phi)), `kernelJ` (the integral J in eq. (25)), `poisson`, `U`, `dotU`, `c4` (Section 3 and eq. (22)), `br` (the bracket).

## Where the proofs differ from the paper

- (1 + |Y|^2)^(-1/2) is written as an integral of Gaussians, not as a Fourier transform in the plane. Positivity of K and its growth with
  |sin phi| can then be read off from a hyperbolic cosine.
- K(0) is computed with the substitution k' = k t and an elementary primitive, not in polar coordinates.
- The step from (22) to (25) is done for the kernels of four sources and then integrated over the bumps. All integrals converge absolutely, because
  every term is bounded by a multiple of one function.

## Check

    python3 check_tables.py          # the tables in HRTStatic.lean are those of ../programs/contraction_maps.json
    lake update
    lake exe cache get
    lake build
    lake env lean HRTAxioms.lean     # statements and axioms

The workflow `lean.yml` does this and replays the declarations of every file of this folder through the kernel with `leanchecker` (Mathlib itself is not replayed).
