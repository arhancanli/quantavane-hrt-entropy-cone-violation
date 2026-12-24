import HRTStatic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The elementary mechanism of Section 1.3

On the null plane the conditional mutual information `I(A:D|X)` is a positive quadratic form `N` of the displacement of
the edge of `X`, and `I(B:C|E) = 0`. The displacements of `BE`, `CE`, `E` are `u_C`, `u_B`, `u_B + u_C`. Then
`Q_E = N(u_C) + N(u_B) - N(u_B + u_C)`, which is negative exactly if the mixed term of `N` is positive.

The four values of the conditional mutual information are HYPOTHESES here (they come from the focusing equation, which is
not formalised).
-/

open MeasureTheory
open scoped InnerProductSpace

namespace HRT

open Party

section Form

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The exact value: `Q_E` is minus the mixed term of `N`. -/
theorem QE_eq_neg_polar (N : QuadraticForm ℝ M) (uB uC : M) {S : Finset Party → ℝ}
    (hBE : condMI S {A} {D} {B, E} = N uC) (hCE : condMI S {A} {D} {C, E} = N uB)
    (hE : condMI S {A} {D} {E} = N (uB + uC)) (hBC : condMI S {B} {C} {E} = 0) :
    QE S = - QuadraticMap.polar N uB uC := by
  rw [QE_eq, hBE, hCE, hE, hBC, QuadraticMap.polar]; ring

/-- **The mechanism.** Under the same hypotheses `Q_E < 0` exactly if `N(u_B) + N(u_C) < N(u_B + u_C)`. -/
theorem QE_neg_iff (N : QuadraticForm ℝ M) (uB uC : M) {S : Finset Party → ℝ}
    (hBE : condMI S {A} {D} {B, E} = N uC) (hCE : condMI S {A} {D} {C, E} = N uB)
    (hE : condMI S {A} {D} {E} = N (uB + uC)) (hBC : condMI S {B} {C} {E} = 0) :
    QE S < 0 ↔ N uB + N uC < N (uB + uC) := by
  rw [QE_eq_neg_polar N uB uC hBE hCE hE hBC, QuadraticMap.polar]
  constructor <;> intro h <;> linarith

/-- The mechanism and Corollary 4 together: such an `S` is not the vector of minimum cuts of a graph. -/
theorem not_minCut_of_superadditive (N : QuadraticForm ℝ M) (uB uC : M) {S : Finset Party → ℝ}
    (hBE : condMI S {A} {D} {B, E} = N uC) (hCE : condMI S {A} {D} {C, E} = N uB)
    (hE : condMI S {A} {D} {E} = N (uB + uC)) (hBC : condMI S {B} {C} {E} = 0)
    (h : N uB + N uC < N (uB + uC)) (c : ℝ) {V : Type*} [Fintype V] [DecidableEq V] (G : Network Party V) :
    ¬ ∀ X ∈ regionsQE, G.S X = S X + c :=
  not_minCut_of_QE_neg ((QE_neg_iff N uB uC hBE hCE hE hBC).2 h) c G

/-- With errors: if each of the four values is known up to `ε`, a mixed term larger than `4 ε` is enough. -/
theorem QE_neg_of_approx (N : QuadraticForm ℝ M) (uB uC : M) {S : Finset Party → ℝ} {ε : ℝ}
    (hBE : |condMI S {A} {D} {B, E} - N uC| ≤ ε) (hCE : |condMI S {A} {D} {C, E} - N uB| ≤ ε)
    (hE : |condMI S {A} {D} {E} - N (uB + uC)| ≤ ε) (hBC : |condMI S {B} {C} {E}| ≤ ε)
    (h : 4 * ε < QuadraticMap.polar N uB uC) : QE S < 0 := by
  rw [abs_le] at hBE hCE hE hBC
  rw [QuadraticMap.polar] at h
  rw [QE_eq]
  linarith [hBE.2, hCE.2, hE.1, hBC.2]

/-- Where positivity enters: a positive semidefinite quadratic form that is subadditive on all pairs is zero. So the
static inequality for all pairs of displacements would force the form to vanish. -/
theorem subadditive_iff_eq_zero (N : QuadraticForm ℝ M) (hN : ∀ u, 0 ≤ N u) :
    (∀ u v, N (u + v) ≤ N u + N v) ↔ N = 0 := by
  constructor
  · intro h
    ext u
    have h1 := h u u
    have h2 : N (u + u) = 4 * N u := by
      rw [← two_smul ℝ u, QuadraticMap.map_smul, smul_eq_mul]; norm_num
    have := hN u
    simp only [QuadraticMap.zero_apply]
    linarith
  · rintro rfl u v
    simp

end Form

/-! ## The shear form: an integral of a square with a nonnegative weight -/

section Shear

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `∫ w |s|^2`: eq. (5) of the paper has the weight `w v_A v_D / 4` and the shear `s = σ[u]`, which is linear in `u`. -/
noncomputable def shearForm (μ : Measure X) (w : X → ℝ) (s : X → H) : ℝ := ∫ x, w x * ‖s x‖ ^ 2 ∂μ

theorem shearForm_nonneg (μ : Measure X) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (s : X → H) : 0 ≤ shearForm μ w s :=
  integral_nonneg fun x => mul_nonneg (hw x) (sq_nonneg _)

/-- The mixed term is twice the integral of `w ⟨s, t⟩`. -/
theorem shearForm_add {μ : Measure X} {w : X → ℝ} {s t : X → H} (hs : Integrable (fun x => w x * ‖s x‖ ^ 2) μ)
    (ht : Integrable (fun x => w x * ‖t x‖ ^ 2) μ) (hst : Integrable (fun x => w x * ⟪s x, t x⟫_ℝ) μ) :
    shearForm μ w (s + t) = shearForm μ w s + shearForm μ w t + 2 * ∫ x, w x * ⟪s x, t x⟫_ℝ ∂μ := by
  unfold shearForm
  have h12 : Integrable (fun x => w x * ‖s x‖ ^ 2 + w x * ‖t x‖ ^ 2) μ := hs.add ht
  rw [← integral_const_mul, ← integral_add hs ht, ← integral_add h12 (hst.const_mul 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  rw [norm_add_sq_real]; ring

/-- If the mixed integral is positive, the shear form is larger on the sum than the sum of its values. -/
theorem shearForm_superadditive {μ : Measure X} {w : X → ℝ} {s t : X → H}
    (hs : Integrable (fun x => w x * ‖s x‖ ^ 2) μ) (ht : Integrable (fun x => w x * ‖t x‖ ^ 2) μ)
    (hst : Integrable (fun x => w x * ⟪s x, t x⟫_ℝ) μ) (h : 0 < ∫ x, w x * ⟪s x, t x⟫_ℝ ∂μ) :
    shearForm μ w s + shearForm μ w t < shearForm μ w (s + t) := by
  rw [shearForm_add hs ht hst]; linarith

end Shear

/-! ## From the expansion of Theorem 2 to the violation -/

/-- If `Q` has the expansion (3) of Theorem 2 with `c_4 > 0`, then `Q < 0` for small `δ` and `0 < η < (c_4/c_2) δ^2 / 2`.
The expansion is a HYPOTHESIS here. -/
theorem violation_of_expansion {Q : ℝ → ℝ → ℝ} {c₄ c₂ C δ₁ : ℝ} (h4 : 0 < c₄) (h2 : 0 < c₂) (hC : 0 ≤ C) (hδ₁ : 0 < δ₁)
    (hQ : ∀ δ η, 0 < δ → δ ≤ δ₁ → 0 < η → η ≤ 1 →
      |Q δ η + c₄ * δ ^ 4 - c₂ * η * δ ^ 2| ≤ C * (δ ^ 6 + η * δ ^ 4)) :
    ∃ δ₀ > 0, ∀ δ η, 0 < δ → δ ≤ δ₀ → 0 < η → η < 1 / 2 * (c₄ / c₂) * δ ^ 2 → Q δ η < 0 := by
  set k : ℝ := 1 / 2 * (c₄ / c₂) with hk
  have hk0 : 0 < k := by positivity
  have hkc : c₂ * k = c₄ / 2 := by rw [hk]; field_simp
  refine ⟨min (min δ₁ 1) (min (1 / (k + 1)) (c₄ / (2 * (C * (1 + k) + 1)))), by positivity, ?_⟩
  intro δ η hδ hδ0 hη hηk
  have a1 : δ ≤ δ₁ := hδ0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have a2 : δ ≤ 1 := hδ0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have a3 : δ * (k + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hδ0.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have a4 : δ * (2 * (C * (1 + k) + 1)) ≤ c₄ :=
    (le_div_iff₀ (by positivity)).1 (hδ0.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsq : δ ^ 2 ≤ δ := by nlinarith
  have hη1 : η ≤ 1 := by nlinarith
  have h := (abs_le.1 (hQ δ η hδ a1 hη hη1)).2
  have b1 : c₂ * η * δ ^ 2 ≤ c₄ / 2 * δ ^ 4 := by
    have : c₂ * η ≤ c₂ * (k * δ ^ 2) := mul_le_mul_of_nonneg_left hηk.le h2.le
    calc c₂ * η * δ ^ 2 ≤ c₂ * (k * δ ^ 2) * δ ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = c₂ * k * δ ^ 4 := by ring
      _ = c₄ / 2 * δ ^ 4 := by rw [hkc]
  have b2 : C * (δ ^ 6 + η * δ ^ 4) ≤ C * (1 + k) * δ ^ 2 * δ ^ 4 := by
    have : η * δ ^ 4 ≤ k * δ ^ 2 * δ ^ 4 := mul_le_mul_of_nonneg_right hηk.le (by positivity)
    calc C * (δ ^ 6 + η * δ ^ 4) ≤ C * (δ ^ 6 + k * δ ^ 2 * δ ^ 4) := by gcongr
      _ = C * (1 + k) * δ ^ 2 * δ ^ 4 := by ring
  have b3 : C * (1 + k) * δ ^ 2 < c₄ / 2 := by
    have : C * (1 + k) * δ ^ 2 ≤ C * (1 + k) * δ := mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith
  have b4 : C * (1 + k) * δ ^ 2 * δ ^ 4 < c₄ / 2 * δ ^ 4 := mul_lt_mul_of_pos_right b3 (by positivity)
  linarith

end HRT
