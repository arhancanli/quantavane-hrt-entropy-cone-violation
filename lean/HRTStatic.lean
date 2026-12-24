import HRTNetwork
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The two static inequalities (Proposition 5 for graphs) and Corollary 4

Five regions `A, B, C, D, E` and the purifier `O`. `QE` is the combination of eq. (1) of the paper, `Q7` that of
eq. (2). Both are nonnegative for the minimum cuts of every finite graph with nonnegative weights. The contraction maps
are the lists `tableQE` (32 entries) and `table7` (128 entries) of `programs/contraction_maps.json`; the finite check is
a computation in the Lean kernel.
-/

open Finset

namespace HRT

/-- The five regions and the purifier `O`. -/
inductive Party | A | B | C | D | E | O
  deriving DecidableEq

open Party

instance : Fintype Party := ⟨{A, B, C, D, E, O}, fun x => by cases x <;> decide⟩

/-- The combination of eq. (1), for any function of the regions. -/
def QE {R : Type*} [AddCommGroup R] (S : Finset Party → R) : R :=
  S {A, B, E} + S {A, C, E} + S {A, D, E} + S {B, D, E} + S {C, D, E}
    - S {A, B, D, E} - S {A, C, D, E} - S {B, C, E} - S {A, E} - S {D, E}

/-- The combination of eq. (2), inequality number 7. -/
def Q7 {R : Type*} [AddCommGroup R] (S : Finset Party → R) : R :=
  S {A, D} + S {B, C} + S {A, B, E} + S {A, C, E} + S {A, D, E} + S {B, D, E} + S {C, D, E}
    - S {A, B, D, E} - S {A, C, D, E} - S {B, C, E} - S {A, E} - S {D, E} - S {A} - S {B} - S {C} - S {D}

/-! ## The contraction maps -/

/-- The regions with sign plus. -/
def LE : Fin 5 → Finset Party := ![{A, B, E}, {A, C, E}, {A, D, E}, {B, D, E}, {C, D, E}]

/-- The regions with sign minus. -/
def RE : Fin 5 → Finset Party := ![{A, B, D, E}, {A, C, D, E}, {B, C, E}, {A, E}, {D, E}]

/-- The map on strings written as numbers, lowest bit first. -/
def tableQE : List ℕ := [
   0, 1, 2, 3, 1, 3, 3, 11, 1, 5, 3, 7, 3, 7, 7, 15,
   2, 3, 6, 7, 3, 7, 7, 15, 3, 7, 7, 15, 19, 23, 23, 31]

/-- The regions with sign plus. -/
def L7 : Fin 7 → Finset Party := ![{A, D}, {B, C}, {A, B, E}, {A, C, E}, {A, D, E}, {B, D, E}, {C, D, E}]

/-- The regions with sign minus. -/
def R7 : Fin 9 → Finset Party := ![{A, B, D, E}, {A, C, D, E}, {B, C, E}, {A, E}, {D, E}, {A}, {B}, {C}, {D}]

/-- The map on strings written as numbers, lowest bit first. -/
def table7 : List ℕ := [
   0, 1, 4, 0, 1, 3, 5, 1, 2, 3, 6, 2, 3, 11, 7, 3,
   1, 3, 0, 1, 3, 11, 1, 3, 3, 11, 2, 3, 11, 43, 3, 11,
   1, 3, 5, 1, 5, 1, 69, 5, 3, 1, 7, 3, 7, 3, 5, 1,
   3, 19, 1, 3, 7, 3, 5, 1, 7, 3, 3, 1, 15, 11, 7, 3,
   2, 3, 6, 2, 3, 1, 7, 3, 6, 2, 134, 6, 7, 3, 6, 2,
   3, 19, 2, 3, 7, 3, 3, 1, 7, 3, 6, 2, 15, 11, 7, 3,
   3, 19, 7, 3, 7, 3, 5, 1, 7, 3, 6, 2, 15, 11, 7, 3,
   19, 275, 3, 19, 23, 19, 7, 3, 23, 19, 7, 3, 31, 27, 15, 11]

/-- A bit string as a number, lowest bit first. -/
def enc {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ i, if x i then 2 ^ (i : ℕ) else 0

/-- The map on bit strings given by a table. -/
def tableMap (T : List ℕ) {n m : ℕ} (x : Fin n → Bool) : Fin m → Bool := fun j => (T.getD (enc x) 0).testBit j

theorem tableQE_boundary : ∀ p : Party,
    tableMap tableQE (fun i => decide (p ∈ LE i)) = fun j => decide (p ∈ RE j) := by decide +kernel

theorem tableQE_flips : ∀ (x : Fin 5 → Bool) (i : Fin 5),
    hammingDist (tableMap tableQE x : Fin 5 → Bool) (tableMap tableQE (Function.update x i (!x i))) ≤ 1 := by
  decide +kernel

theorem table7_boundary : ∀ p : Party,
    tableMap table7 (fun i => decide (p ∈ L7 i)) = fun j => decide (p ∈ R7 j) := by decide +kernel

theorem table7_flips : ∀ (x : Fin 7 → Bool) (i : Fin 7),
    hammingDist (tableMap table7 x : Fin 9 → Bool) (tableMap table7 (Function.update x i (!x i))) ≤ 1 := by
  decide +kernel

/-- The map of `QE` does not increase the Hamming distance, for all pairs of strings. -/
theorem tableQE_contraction (x y : Fin 5 → Bool) :
    hammingDist (tableMap tableQE x : Fin 5 → Bool) (tableMap tableQE y) ≤ hammingDist x y :=
  hamming_contraction_of_flips _ tableQE_flips x y

/-- The map of `Q7` does not increase the Hamming distance, for all pairs of strings. -/
theorem table7_contraction (x y : Fin 7 → Bool) :
    hammingDist (tableMap table7 x : Fin 9 → Bool) (tableMap table7 y) ≤ hammingDist x y :=
  hamming_contraction_of_flips _ table7_flips x y

/-- Control: one bit changed in the table (the control of the program in the paper) and the check fails. -/
theorem altered_table_rejected :
    ¬ ∀ (x : Fin 5 → Bool) (i : Fin 5), hammingDist (tableMap (tableQE.set 1 (1 + 16)) x : Fin 5 → Bool)
      (tableMap (tableQE.set 1 (1 + 16)) (Function.update x i (!x i))) ≤ 1 := by
  decide +kernel

/-! ## Proposition 5 for graphs -/

section Graphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Proposition 5, eq. (1), for graphs**: `Q_E ≥ 0` for the minimum cuts of every finite graph with nonnegative
weights. -/
theorem QE_nonneg (N : Network Party V) : 0 ≤ QE N.S := by
  have h := N.sum_S_le_of_hamming LE RE (tableMap tableQE) tableQE_boundary tableQE_contraction
  have hL : ∑ i, N.S (LE i) = N.S {A, B, E} + N.S {A, C, E} + N.S {A, D, E} + N.S {B, D, E} + N.S {C, D, E} :=
    Fin.sum_univ_five _
  have hR : ∑ i, N.S (RE i) = N.S {A, B, D, E} + N.S {A, C, D, E} + N.S {B, C, E} + N.S {A, E} + N.S {D, E} :=
    Fin.sum_univ_five _
  rw [hL, hR] at h
  unfold QE
  linarith

/-- **Proposition 5, eq. (2), for graphs**: `Q_7 ≥ 0` for the minimum cuts of every finite graph with nonnegative
weights. -/
theorem Q7_nonneg (N : Network Party V) : 0 ≤ Q7 N.S := by
  have h := N.sum_S_le_of_hamming L7 R7 (tableMap table7) table7_boundary table7_contraction
  have hL : ∑ i, N.S (L7 i) = N.S {A, D} + N.S {B, C} + N.S {A, B, E} + N.S {A, C, E} + N.S {A, D, E} + N.S {B, D, E}
      + N.S {C, D, E} := Fin.sum_univ_seven _
  have hR : ∑ i, N.S (R7 i) = N.S {A, B, D, E} + N.S {A, C, D, E} + N.S {B, C, E} + N.S {A, E} + N.S {D, E} + N.S {A}
      + N.S {B} + N.S {C} + N.S {D} := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl
  rw [hL, hR] at h
  unfold Q7
  linarith

/-! ## Corollary 4 -/

/-- The ten regions of eq. (1). -/
def regionsQE : Finset (Finset Party) :=
  {{A, B, E}, {A, C, E}, {A, D, E}, {B, D, E}, {C, D, E}, {A, B, D, E}, {A, C, D, E}, {B, C, E}, {A, E}, {D, E}}

/-- `Q_E` uses only the ten regions, and a common constant cancels in it. -/
theorem QE_congr_add_const {s t : Finset Party → ℝ} {c : ℝ} (h : ∀ X ∈ regionsQE, t X = s X + c) : QE t = QE s := by
  simp only [regionsQE, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  unfold QE
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  ring

/-- **Corollary 4 for graphs**: if `Q_E(s) < 0`, then no finite graph with nonnegative weights has the ten numbers
`s X`, with any common constant `c` added, as its minimum cuts for the ten regions. -/
theorem not_minCut_of_QE_neg {s : Finset Party → ℝ} (hs : QE s < 0) (c : ℝ) (N : Network Party V) :
    ¬ ∀ X ∈ regionsQE, N.S X = s X + c := fun h =>
  absurd (QE_nonneg N) (by rw [QE_congr_add_const h]; exact not_le.2 hs)

end Graphs

/-- The vectors of minimum cuts of all finite graphs with nonnegative weights. -/
def graphVectors : Set (Finset Party → ℝ) :=
  {s | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (N : Network Party V), s = N.S}

/-- `Q_E ≥ 0` on the closed convex hull of all min-cut vectors. -/
theorem QE_nonneg_of_mem_closure {s : Finset Party → ℝ} (hs : s ∈ closure (convexHull ℝ graphVectors)) : 0 ≤ QE s := by
  have hconv : Convex ℝ {s : Finset Party → ℝ | 0 ≤ QE s} := by
    intro x hx y hy a b ha hb _
    have hx' : 0 ≤ QE x := hx
    have hy' : 0 ≤ QE y := hy
    have : QE (a • x + b • y) = a * QE x + b * QE y := by
      simp only [QE, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    show 0 ≤ QE (a • x + b • y)
    rw [this]; positivity
  have hclosed : IsClosed {s : Finset Party → ℝ | 0 ≤ QE s} := by
    refine isClosed_le continuous_const ?_
    unfold QE
    fun_prop
  refine closure_minimal (convexHull_min ?_ hconv) hclosed hs
  rintro _ ⟨V, _, _, N, rfl⟩
  exact QE_nonneg N

/-- **Corollary 4 for the cone**: a vector with `Q_E < 0`, with any common constant added on the ten regions, does not
agree on the ten regions with any vector in the closed convex hull of the min-cut vectors. -/
theorem not_mem_cone_of_QE_neg {s t : Finset Party → ℝ} (hs : QE s < 0) (c : ℝ) (h : ∀ X ∈ regionsQE, t X = s X + c) :
    t ∉ closure (convexHull ℝ graphVectors) := fun ht =>
  absurd (QE_nonneg_of_mem_closure ht) (by rw [QE_congr_add_const h]; exact not_le.2 hs)

/-! ## Algebra of the two combinations -/

/-- Conditional mutual information `I(X:Y|Z)` of a function of the regions, for disjoint `X, Y, Z`. -/
def condMI (S : Finset Party → ℝ) (X Y Z : Finset Party) : ℝ := S (X ∪ Z) + S (Y ∪ Z) - S (X ∪ Y ∪ Z) - S Z

/-- First part of the identity (6) of the paper. -/
theorem QE_eq (S : Finset Party → ℝ) :
    QE S = condMI S {A} {D} {B, E} + condMI S {A} {D} {C, E} + condMI S {B} {C} {E} - condMI S {A} {D} {E} := by
  have e1 : ({A} ∪ {B, E} : Finset Party) = {A, B, E} := by decide
  have e2 : ({D} ∪ {B, E} : Finset Party) = {B, D, E} := by decide
  have e3 : ({A} ∪ {D} ∪ {B, E} : Finset Party) = {A, B, D, E} := by decide
  have e4 : ({A} ∪ {C, E} : Finset Party) = {A, C, E} := by decide
  have e5 : ({D} ∪ {C, E} : Finset Party) = {C, D, E} := by decide
  have e6 : ({A} ∪ {D} ∪ {C, E} : Finset Party) = {A, C, D, E} := by decide
  have e7 : ({B} ∪ {E} : Finset Party) = {B, E} := by decide
  have e8 : ({C} ∪ {E} : Finset Party) = {C, E} := by decide
  have e9 : ({B} ∪ {C} ∪ {E} : Finset Party) = {B, C, E} := by decide
  have e10 : ({A} ∪ {E} : Finset Party) = {A, E} := by decide
  have e11 : ({D} ∪ {E} : Finset Party) = {D, E} := by decide
  have e12 : ({A} ∪ {D} ∪ {E} : Finset Party) = {A, D, E} := by decide
  simp only [condMI, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, QE]
  ring

/-- Second part of the identity (6): `Q_7 = Q_E - I(A:D) - I(B:C)`. -/
theorem Q7_eq (S : Finset Party → ℝ) :
    Q7 S = QE S - (S {A} + S {D} - S {A, D}) - (S {B} + S {C} - S {B, C}) := by
  unfold Q7 QE; ring

/-- Corollary 3 without its limits: with subadditivity for `A, D` and for `B, C`, `Q_E < 0` implies `Q_7 < 0`. -/
theorem Q7_neg_of_QE_neg {S : Finset Party → ℝ} (h : QE S < 0) (hAD : S {A, D} ≤ S {A} + S {D})
    (hBC : S {B, C} ≤ S {B} + S {C}) : Q7 S < 0 := by
  rw [Q7_eq]; linarith

/-- The table (9): on the product of the variables of `M ⊆ {A, B, C, D}` the signed sum is `-1` for
`AD, BC, ABD, ACD` and `0` for the others. -/
theorem q_table : ∀ M ∈ ({A, B, C, D} : Finset Party).powerset,
    QE (fun X => if M ⊆ X then (1 : ℤ) else 0)
      = if M ∈ ({{A, D}, {B, C}, {A, B, D}, {A, C, D}} : Finset (Finset Party)) then -1 else 0 := by
  decide +kernel

/-! ## A test of the definitions -/

/-- One edge of weight `1` between a vertex of `A` and a vertex of the purifier. -/
def oneEdge : Network Party Bool where
  w u v := if u = v then 0 else 1
  symm u v := by simp [eq_comm]
  nonneg u v := by split_ifs <;> norm_num
  lab v := if v then some A else some O

/-- The minimum cut for `A` in this graph is `1`. -/
theorem oneEdge_S : oneEdge.S {A} = 1 := by
  obtain ⟨U, hU, h⟩ := (oneEdge.isLeast_S {A}).1
  have h1 : true ∈ U := (hU true A rfl).2 (by decide)
  have h2 : false ∉ U := fun h => absurd ((hU false O rfl).1 h) (by decide)
  have : U = {true} := by ext v; cases v <;> simp [h1, h2]
  rw [← h, this, Network.cut, show ({true} : Finset Bool)ᶜ = {false} by decide]
  simp [oneEdge]

end HRT
