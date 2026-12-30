# Holographic entropies of regions near a null plane violate a static entropy inequality

**Arhan Canli** (Quantavane). Preprint, version 1.4, 30 December 2026: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

In a static holographic spacetime the entropy of a boundary region is the area of a minimal surface (Ryu and Takayanagi, RT). These entropies obey infinitely many linear inequalities, for example strong subadditivity and the monogamy of mutual information. For time-dependent configurations the entropy is the area of an extremal surface (Hubeny, Rangamani and Takayanagi, HRT). Do the HRT entropies obey the same inequalities? This was proved in three bulk dimensions for simply connected spacetimes, and expected in every dimension.

This paper shows that in four bulk dimensions the answer is no, already in the vacuum. The inequality

    S(ABE) + S(ACE) + S(ADE) + S(BDE) + S(CDE) >= S(ABDE) + S(ACDE) + S(BCE) + S(AE) + S(DE)

holds in every static state. In pure AdS4, without matter, there are five regions on one spacelike boundary slice whose HRT entropies violate it.

## The regions and the reason
E is close to a half-plane or a disc. A, B, C, D are thin lenses along its edge, in the order B, A, C, D. B and C are cut out of E almost along one null direction, A and D out of the complement almost along the other one. All extremal surfaces then lie near one null plane, where the inequality is saturated. The conditional mutual information I(A:D|X) is a positive quadratic form in the displacement of the edge of X: the square of the shear of its extremal surface. Its positivity is strong subadditivity. The static inequality would need this form to be subadditive, and a positive quadratic form with a positive mixed term is not. In three bulk dimensions there is no shear and no effect.

## Results
- **Theorem 1.** For one explicit layout, with lenses of size delta <= 1e-6 and a tilt 0 < eta <= 1e-7 delta^2 away from the null directions, the HRT entropies satisfy 4G (left side minus right side) <= -2e-11 delta^4 < 0. The extremal surfaces are constructed, and the maximin form and the extremal form of the HRT formula are shown to agree for them.
- **Theorem 2.** For every layout in this order and all delta below an explicit bound the difference is -c4 delta^4 + c2 eta delta^2 up to delta^6 and eta delta^4, with c4 >= (12/pi^3)(132 ln 2 - 91)[bc][ad] > 0.
- **Theorem 12 (new in version 1.1, computer-assisted).** For one explicit layout of ordinary size, delta = 3/10 and eta = 1/50000, the maximin entropies satisfy -2.862e-7 <= 4G (left side minus right side) <= -1.836e-7 < 0, for AdS radius one. The proof is a two-sided bound by integrals over an explicit trial surface, and an enclosure of these integrals by programs with rigorous error bounds. It is about the maximin form of the formula only.
- **Formal proofs (new in version 1.2, folder `lean`).** The static inequality for minimum cuts of finite graphs with nonnegative weights, Corollary 4 for graphs, the algebra of the mechanism, and the lower bound for the coefficient c4, defined by its integral (22), are proved in Lean 4. Theorems 1, 2 and 12 are not formalized. The table in [`lean/README.md`](lean/README.md) says for each statement what is assumed.
- The related inequality with six more terms (number 7 in arXiv:2508.21823, one of the inequalities of Bao, Nezami, Ooguri, Stoica, Sully and Walter) is violated too, in the maximin form of the entropies, if the entropies of the six regions without E (A, B, C, D, AD, BC) are finite after a subtraction. In the extremal form subadditivity for the lenses is assumed instead (Corollary 3).
- No graph model by minimal cuts reproduces the entropies of these regions. No single Riemannian slice has them as the regulated areas of its minimal surfaces, if in this slice the upper and the lower limit of the regulated areas agree (Corollary 4).
- **Numerical, without expansion:** three solvers that share no code give the same values and show the violation for lenses of ordinary size, up to a displacement of about 0.45 times the radius of the disc. For example -3.8625e-7 at displacement 0.3 and eta = 2e-5.

## What was known
- N. Bao and C. Ferko ([arXiv:2608.25287](https://arxiv.org/abs/2608.25287)) is the nearest work. They have the reduced inequality, its use on the null plane, the area functional for two null displacements, and the pair formula for a second displacement that is common to all regions. That the inequality holds for the regulated HRT entropies of their regions, near a light cone, is a stated assumption there. New here is that the second displacement differs from region to region.
- G. Grimaldi, M. Headrick and V. Hubeny ([arXiv:2508.21823](https://arxiv.org/abs/2508.21823)): no violation at first order in the state for regions on one light cone. A. Wall ([arXiv:1211.3494](https://arxiv.org/abs/1211.3494)): strong subadditivity and monogamy in every dimension. B. Czech and X. Dong ([arXiv:1905.03787](https://arxiv.org/abs/1905.03787)): three bulk dimensions.
- A. Mishra and A. Senthilkumar (public notes, [github.com/anshM123/MAJOR](https://github.com/anshM123/MAJOR), November 2026) pose the question for vacuum AdS4 with arbitrary boundary slices.
  They also give a proof, under regularity hypotheses, that all static inequalities persist under small perturbations of a time-symmetric configuration. We have not checked it. The lenses here are not such perturbations.
- The question is also listed in the collection Physics Commons, problems PC-38 and PC-986. For AdS3, T. Chen submitted there ([issue 6776](https://github.com/OpenRSI-Foundation/physics-commons/issues/6776), 24 December 2026) a Lean proof of another inequality, the cyclic one for five parties, for one boundary of a rotating wormhole. We did not check that proof.
- **Found independently at the same time.** H. Ennoura ([arXiv:2612.41508](https://arxiv.org/abs/2612.41508), 24 December 2026) shows that the vacuum violates a static inequality in four or more bulk dimensions. E. Root ([github.com/eli-root/rt-hrt-4d-counterexample](https://github.com/eli-root/rt-hrt-4d-counterexample), public since 25 December 2026) proves a violation in pure AdS4, and on 26 December a violation with all regions at one time on a flat, static boundary, which this paper does not contain. X.-X. Ju and E. Root ([arXiv:2612.46673](https://arxiv.org/abs/2612.46673), 29 December 2026) published the first of these two results as a paper; by their account they found it on 24 December. They compute the leading term by a short argument, report a verification in Lean, and point out that all stabilizer states obey the inequality, so that its violation also takes the entropies out of the stabilizer entropy cone. Version 1.0 of this paper was public on 23 December 2026 (UTC). We have not checked the other proofs.
- We have not found an earlier violation. The paper says where we searched and which sources we could not search.

## What is not claimed
- No known law of quantum mechanics is violated. The inequality is a property of static holographic states, not of all quantum states. Strong subadditivity and monogamy hold for these regions.
- The proof is for four bulk dimensions. The violation is small, and the regions are close to light-like. All statements are at leading order in Newton's constant.
- "Least extremal surface" means least in a class of extremal surfaces that is defined in the paper; it contains all that are twice differentiable up to the conformal boundary and bound a uniformly spacelike region.
- For the statement about inequality number 7 it is not proved that the entropies of the regions without E are finite after a subtraction: the edges of these regions have cusps. For the extremal form subadditivity for the thin lenses alone is assumed in this paper; for small displacement it is proved in the later paper on the inequality map (Lemma 10 there), for a class of extremal surfaces defined there.
- For the layout of Theorem 12 it is not proved that the extremal surfaces exist, so nothing is claimed about the extremal form there. The two programs of that proof share their formulas and trial functions, so they are not independent of each other.
- The numerical values of the three solvers have no rigorous error bounds.

## Later papers
- [Which static entropy inequalities fail in this way](https://github.com/arhancanli/quantavane-hrt-inequality-map): in every bulk dimension D >= 4 the inequality above and others, among them the toric (3,3) inequality, fail for thin lenses. The cyclic ones are obeyed by thin lenses at small displacement; whether they hold for all regions is open.
- [Cyclic inequalities with the symmetry of a regular polygon](https://github.com/arhancanli/quantavane-hrt-polygon-symmetry): a proof for symmetric arrangements in time-dependent states, under the assumptions of Wall's maximin theorem.
- [A curved bound](https://github.com/arhancanli/quantavane-entropy-cone-curved-boundary): static states and thin lenses near one light plane, at small displacement, obey a bound with square roots in place of the inequality above. Whether all regions obey it is open.
- [Regions with corners](https://github.com/arhancanli/quantavane-null-corner-entropy): displacements as large as the distances. The violation grows in proportion to the logarithm of the range of distances (maximin form, limit of fine teeth, a slice with light-like pieces).

## Programs
Python 3.9 or newer with `numpy` and `scipy`; `coefficient.py` and the folder `certificate` also need `python-flint`, and `certificate/ballcert.cpp` a C++17 compiler. Each program contains controls and prints one line `RESULT` at the end; for the folder `certificate` this is done by `combine.py` and `point_control.py`. See `programs/README.txt`.

| Program | What it does |
|---|---|
| `static_inequality.py` | exact check of the contraction maps, which prove the static inequality |
| `coefficient.py` | the coefficient c4: ball arithmetic, closed form, direct integrals |
| `theorem1_constants.py` | the constants in the proof of Theorem 1 |
| `existence_constants.py` | the constants in the existence proof, among them the bound delta_1 >= 3.8e-4 |
| `extremal_hemisphere.py`, `extremal_half_plane.py`, `extremal_global.py` | the three solvers S, F, T |
| `evaluate.py` | the columns S and F of the table of the paper, from the output lines in `programs/output` |
| `null_reductions.py` | which other five-party inequalities can be reached by the same mechanism |
| `certificate/` | the proof of Theorem 12: two programs with rigorous error bounds, trial data, controls, printed lines |

    cd programs && ./run_and_check.sh python3 static_inequality.py

The bounds of Theorem 12 from the printed lines of both programs (under a second), and the complete computation with the C++ program (about one minute):

    cd programs/certificate && python3 combine.py both output/areas_arb.txt output/areas_ball.txt
    g++ -O3 -std=c++17 -ffp-contract=off -o ballcert ballcert.cpp && python3 runs.py ball > lines_ball.txt && python3 combine.py ball lines_ball.txt

The program in ball arithmetic (Arb) takes about seven hours of processor time; the workflow `certificate.yml` runs everything in about 26 minutes in parallel jobs.

## Versions
- 1.0 (24 December 2026): first version.
- 1.1 (24 December 2026): Theorem 12 (Section 10 of the paper) and `programs/certificate`. The other results are unchanged, and so are the numbers of theorems, equations and tables. Sections 10 and 11 of version 1.0 are now Sections 11 and 12.
- 1.2 (24 December 2026): folder `lean` with formal proofs of parts of the paper. The theorems, their proofs in the paper and all numbers are unchanged.
- 1.3 (30 December 2026): corrections, see the next section.
- 1.4 (30 December 2026): the paper of X.-X. Ju and E. Root and two later papers of ours are cited, and the open questions say what has been answered since. One date is corrected: E. Root's repository has been public since 25 December (UTC), not 24 December. Theorems, proofs, numbers and programs are unchanged.

### Changes since version 1.2
Theorems 1, 2 and 12, the propositions and lemmas, all numbers of version 1.2, the numbering and the programs are unchanged.
- **One sentence was not proved.** Section 2.2 said that, with a cutoff, "the conclusion holds for the regulated areas". This is a statement about limits, and versions 1.0 to 1.2 gave no proof. The last clause of Corollary 4, on minimal surfaces in one Riemannian slice, rested on it. Now there is a proved inequality between lower and upper limits, and the clause has a condition: both limits agree in that slice for the five regions with the minus sign. The statements about graphs and the static entropy cone, and Q_E < 0 itself, are not affected.
- **Corollary 3 has another assumption in the maximin form.** Subadditivity for the lenses, assumed before, has a short proof there (end of Section 2.3). What is assumed instead, and not proved, is that six entropies are finite after a subtraction. For the extremal form the old assumption stays.
- **A paragraph on a finite cutoff** at the end of Section 9, with new numbers from one of the three solvers. The values in the table there have no cutoff. A test with a cutoff in the height z that is not small gives a positive value of Q_E in the example, which hides the violation; with smaller cutoffs the value is negative and approaches the one in the table. The program of this test is not in the repository.
- References to related and later work, among them the two independent results of H. Ennoura and E. Root. The preprint of B. Zhao that we cite was withdrawn by its author on 24 December 2026; the text now says so.
- The clause in the section "Status" that nobody outside the project has checked the paper is removed. This version does not claim an outside check.

## Status
Not peer reviewed. Parts of the paper have been formalized in Lean 4 (folder `lean`): the static inequality for minimum cuts of finite graphs, the algebra of Section 1.3 with the four conditional mutual informations as assumptions, and the bound (4) for c4 as defined by the integral (22). Theorems 1, 2 and 12 and the expansion (3) of the areas have not. AI tools were used for assistance in all parts of this work: finding and writing the proofs, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs and Lean files: MIT (`LICENSE-CODE`).
