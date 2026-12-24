import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Minimum cuts of finite weighted graphs, and the method of contraction maps

`Network P V` is a finite graph with vertex set `V`, real edge weights `w u v ≥ 0` and boundary labels from the
set `P` of parties (the purifier is one of the parties). `N.S X` is the least weight of a cut that separates the
boundary vertices with a label in `X` from the other boundary vertices.

Main result: `Network.sum_S_le_of_contraction`: a contraction map proves the inequality
`∑ j, β j * S (R j) ≤ ∑ i, α i * S (L i)` for the minimum cuts of every such graph.
-/

open Finset

namespace HRT

/-- A graph on `V` with nonnegative symmetric weights (`w u v = 0`: no edge; parallel edges are merged by adding their
weights). `lab v = some p` says that `v` is a boundary vertex of the party `p`, `lab v = none` that `v` is an inner
vertex. A party may have several boundary vertices, or none. -/
structure Network (P V : Type*) where
  w : V → V → ℝ
  symm : ∀ u v, w u v = w v u
  nonneg : ∀ u v, 0 ≤ w u v
  lab : V → Option P

section Cuts

variable {P V : Type*} [Fintype V] [DecidableEq V]

/-- Total weight of the edges with exactly one end in `U`, each counted once, from its end in `U`. -/
def Network.cut (N : Network P V) (U : Finset V) : ℝ := ∑ u ∈ U, ∑ v ∈ Uᶜ, N.w u v

/-- `U` is a cut for the region `X`: a boundary vertex lies in `U` exactly if its party belongs to `X`. -/
def Network.IsCut (N : Network P V) (X : Finset P) (U : Finset V) : Prop :=
  ∀ v p, N.lab v = some p → (v ∈ U ↔ p ∈ X)

theorem Network.exists_isCut (N : Network P V) (X : Finset P) : ∃ U, N.IsCut X U := by
  classical
  refine ⟨univ.filter fun v => ∃ p ∈ X, N.lab v = some p, fun v p h => ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨q, hq, hv⟩
    rw [h] at hv
    exact (Option.some.inj hv) ▸ hq
  · exact fun hp => ⟨p, hp, h⟩

open Classical in
/-- All cuts for `X`. -/
noncomputable def Network.cuts (N : Network P V) (X : Finset P) : Finset (Finset V) := univ.filter (N.IsCut X)

theorem Network.mem_cuts (N : Network P V) (X : Finset P) (U : Finset V) : U ∈ N.cuts X ↔ N.IsCut X U := by
  simp [Network.cuts]

theorem Network.cuts_nonempty (N : Network P V) (X : Finset P) : (N.cuts X).Nonempty := by
  obtain ⟨U, hU⟩ := N.exists_isCut X
  exact ⟨U, (N.mem_cuts X U).2 hU⟩

/-- The entropy of the region `X` in the graph model: the least weight of a cut for `X`. -/
noncomputable def Network.S (N : Network P V) (X : Finset P) : ℝ := (N.cuts X).inf' (N.cuts_nonempty X) N.cut

/-- `S X` is the minimum of the weights of the cuts for `X`. -/
theorem Network.isLeast_S (N : Network P V) (X : Finset P) : IsLeast {s | ∃ U, N.IsCut X U ∧ N.cut U = s} (N.S X) := by
  constructor
  · obtain ⟨U, hU, h⟩ := Finset.exists_mem_eq_inf' (N.cuts_nonempty X) N.cut
    exact ⟨U, (N.mem_cuts X U).1 hU, h.symm⟩
  · rintro s ⟨U, hU, rfl⟩
    exact Finset.inf'_le _ ((N.mem_cuts X U).2 hU)

theorem Network.S_le (N : Network P V) {X : Finset P} {U : Finset V} (h : N.IsCut X U) : N.S X ≤ N.cut U :=
  (N.isLeast_S X).2 ⟨U, h, rfl⟩

/-- Weighted Hamming distance of two bit strings. -/
def wdist {ι : Type*} [Fintype ι] (a : ι → ℝ) (x y : ι → Bool) : ℝ := ∑ i, if x i = y i then 0 else a i

theorem wdist_self {ι : Type*} [Fintype ι] (a : ι → ℝ) (x : ι → Bool) : wdist a x x = 0 := by simp [wdist]

theorem wdist_triangle {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (x y z : ι → Bool) :
    wdist a x z ≤ wdist a x y + wdist a y z := by
  unfold wdist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := ha i
  by_cases h1 : x i = y i <;> by_cases h2 : y i = z i <;> by_cases h3 : x i = z i <;> simp_all

theorem wdist_one {ι : Type*} [Fintype ι] (x y : ι → Bool) : wdist (fun _ => 1) x y = (hammingDist x y : ℝ) := by
  unfold wdist hammingDist
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x i = y i <;> simp [h]

/-- The weight of a cut as a sum over all ordered pairs of vertices. -/
theorem Network.cut_eq_half (N : Network P V) (U : Finset V) (b : V → Bool) (hb : ∀ v, b v = true ↔ v ∈ U) :
    N.cut U = 1 / 2 * ∑ u, ∑ v, N.w u v * (if b u = b v then 0 else 1) := by
  have h1 : N.cut U = ∑ u, ∑ v, if (b u = true ∧ b v = false) then N.w u v else 0 := by
    unfold Network.cut
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun u => u ∈ U)]
    have hz : ∑ u ∈ univ.filter (fun u => ¬ u ∈ U), (∑ v, if (b u = true ∧ b v = false) then N.w u v else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => ?_
      rw [if_neg]
      rintro ⟨h, _⟩
      exact (Finset.mem_filter.1 hu).2 ((hb u).1 h)
    rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    have hu' := (hb u).2 hu
    have hv := hb v
    cases h : b v <;> simp_all
  have h2 : N.cut U = ∑ u, ∑ v, if (b v = true ∧ b u = false) then N.w u v else 0 := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [N.symm]
  have h3 : ∑ u, ∑ v, N.w u v * (if b u = b v then 0 else 1) = N.cut U + N.cut U := by
    nth_rewrite 1 [h1]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases b u <;> cases b v <;> simp
  rw [h3]; ring

/-- A weighted sum of cut weights counts every pair of vertices with the weighted distance of its two strings. -/
theorem Network.sum_cut (N : Network P V) {ι : Type*} [Fintype ι] (a : ι → ℝ) (U : ι → Finset V) (x : V → ι → Bool)
    (hx : ∀ v i, x v i = true ↔ v ∈ U i) :
    ∑ i, a i * N.cut (U i) = 1 / 2 * ∑ u, ∑ v, N.w u v * wdist a (x u) (x v) := by
  have h : ∀ i, a i * N.cut (U i) = 1 / 2 * ∑ u, ∑ v, N.w u v * (if x u i = x v i then 0 else a i) := by
    intro i
    rw [N.cut_eq_half (U i) (fun v => x v i) (fun v => hx v i), mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : x u i = x v i <;> simp [h, mul_comm]
  simp_rw [h, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [wdist, Finset.mul_sum]

/-- **A contraction map proves the inequality for graph min-cuts.** `L i` and `R j` are the regions on the larger and on
the smaller side, with coefficients `α i` and `β j ≥ 0`. The map `f` on bit strings sends the string of each party `p`
(which `L i` contain `p`) to the string of `p` on the other side (which `R j` contain `p`), and it does not increase
the weighted Hamming distance. Then the inequality holds for every finite graph with nonnegative weights. -/
theorem Network.sum_S_le_of_contraction [DecidableEq P] (N : Network P V) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : ι → Finset P) (R : κ → Finset P) (α : ι → ℝ) (β : κ → ℝ) (hβ : ∀ j, 0 ≤ β j)
    (f : (ι → Bool) → (κ → Bool))
    (hbdry : ∀ p : P, f (fun i => decide (p ∈ L i)) = fun j => decide (p ∈ R j))
    (hcontr : ∀ x y, wdist β (f x) (f y) ≤ wdist α x y) :
    ∑ j, β j * N.S (R j) ≤ ∑ i, α i * N.S (L i) := by
  choose U hU hUS using fun i => (N.isLeast_S (L i)).1
  let x : V → ι → Bool := fun v i => decide (v ∈ U i)
  let U' : κ → Finset V := fun j => univ.filter fun v => f (x v) j = true
  have hcut : ∀ j, N.IsCut (R j) (U' j) := by
    intro j v p hv
    have hxv : x v = fun i => decide (p ∈ L i) := by
      funext i
      simp only [x, decide_eq_decide]
      exact hU i v p hv
    simp [U', hxv, hbdry p]
  calc ∑ j, β j * N.S (R j) ≤ ∑ j, β j * N.cut (U' j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (N.S_le (hcut j)) (hβ j)
    _ = 1 / 2 * ∑ u, ∑ v, N.w u v * wdist β (f (x u)) (f (x v)) :=
        N.sum_cut β U' (fun v => f (x v)) (by simp [U'])
    _ ≤ 1 / 2 * ∑ u, ∑ v, N.w u v * wdist α (x u) (x v) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (hcontr _ _) (N.nonneg u v)
    _ = ∑ i, α i * N.cut (U i) := (N.sum_cut α U x (by simp [x])).symm
    _ = ∑ i, α i * N.S (L i) := by simp_rw [hUS]

/-- The case of unit coefficients, with the ordinary Hamming distance. -/
theorem Network.sum_S_le_of_hamming [DecidableEq P] (N : Network P V) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : ι → Finset P) (R : κ → Finset P) (f : (ι → Bool) → (κ → Bool))
    (hbdry : ∀ p : P, f (fun i => decide (p ∈ L i)) = fun j => decide (p ∈ R j))
    (hcontr : ∀ x y, hammingDist (f x) (f y) ≤ hammingDist x y) :
    ∑ j, N.S (R j) ≤ ∑ i, N.S (L i) := by
  have := N.sum_S_le_of_contraction L R (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) f hbdry
    (fun x y => by rw [wdist_one, wdist_one]; exact_mod_cast hcontr x y)
  simpa using this

end Cuts

/-- It is enough to test strings that differ in one place. -/
theorem hamming_contraction_of_flips {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : (ι → Bool) → (κ → Bool)) (h : ∀ x i, hammingDist (f x) (f (Function.update x i (!x i))) ≤ 1) :
    ∀ x y, hammingDist (f x) (f y) ≤ hammingDist x y := by
  have key : ∀ s : Finset ι, ∀ x y : ι → Bool, (∀ i ∉ s, x i = y i) →
      hammingDist (f x) (f y) ≤ ∑ i ∈ s, if x i = y i then 0 else 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x y hxy
      have : x = y := funext fun i => hxy i (by simp)
      simp [this]
    | insert a s ha ih =>
      intro x y hxy
      have h2 := ih (Function.update x a (y a)) y (by
        intro i hi
        by_cases hia : i = a
        · subst hia; simp
        · rw [Function.update_of_ne hia]; exact hxy i (by simp [hia, hi]))
      have h3 : (∑ i ∈ s, if Function.update x a (y a) i = y i then 0 else 1) = ∑ i ∈ s, if x i = y i then 0 else 1 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (fun hia : i = a => ha (hia ▸ hi))]
      have h4 : hammingDist (f x) (f (Function.update x a (y a))) ≤ if x a = y a then 0 else 1 := by
        by_cases hxa : x a = y a
        · rw [← hxa, Function.update_eq_self]; simp
        · have : y a = !x a := by revert hxa; cases x a <;> cases y a <;> simp
          rw [if_neg hxa, this]
          exact h x a
      rw [Finset.sum_insert ha]
      have := hammingDist_triangle (f x) (f (Function.update x a (y a))) (f y)
      omega
  intro x y
  have := key univ x y (by simp)
  rwa [show (∑ i, if x i = y i then 0 else 1) = hammingDist x y by
    unfold hammingDist; rw [Finset.card_filter]; exact Finset.sum_congr rfl fun i _ => by by_cases h : x i = y i <;> simp [h]] at this

end HRT
