import HRTValue
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# From eq. (25) to eq. (26): geodesic coordinates

`kernelJ A B C D` is the integral over the half plane in eq. (25), for four points of the line. For `B < A < C < D`
it equals `K φ / (|B-C|⁴ |A-D|⁴)` with an angle `φ`, `cos φ ≠ 0` (`kernelJ_eq`). The proof is the change of variables
from the half plane to the plane of the hyperboloid, centred at the point where the two geodesics cross.
-/

open MeasureTheory Set Real

namespace HRT

/-- The half plane, with coordinates `x = (z, y)`, `z > 0`. -/
def halfPlane : Set (ℝ × ℝ) := {x | 0 < x.1}

theorem measurableSet_halfPlane : MeasurableSet halfPlane := measurableSet_lt measurable_const measurable_fst

/-- `ϱ_p = z / (z² + (y - p)²)`. -/
noncomputable def rho (p : ℝ) (x : ℝ × ℝ) : ℝ := x.1 / (x.1 ^ 2 + (x.2 - p) ^ 2)

/-- The angle between the vertical and the line from `(z, y)` to the source `p`. -/
noncomputable def ang (p : ℝ) (x : ℝ × ℝ) : ℝ := arctan ((x.2 - p) / x.1)

/-- The integral over the half plane in eq. (25), with the measure `dz dy / z²`. -/
noncomputable def kernelJ (A B C D : ℝ) : ℝ :=
  ∫ x in halfPlane, rho A x ^ 2 * rho D x ^ 2 * (rho B x ^ 2 * rho C x ^ 2) * cos (4 * (ang B x - ang C x)) * (x.1 ^ 2)⁻¹

/-- The hyperbolic sine of the signed distance from the geodesic with the ends `p < q`. -/
noncomputable def Qd (p q : ℝ) (x : ℝ × ℝ) : ℝ := (x.1 ^ 2 + (x.2 - p) * (x.2 - q)) / (x.1 * (q - p))

theorem one_add_Qd_sq {p q : ℝ} (hpq : p < q) {x : ℝ × ℝ} (hx : 0 < x.1) :
    1 + Qd p q x ^ 2 = (x.1 ^ 2 + (x.2 - p) ^ 2) * (x.1 ^ 2 + (x.2 - q) ^ 2) / (x.1 ^ 2 * (q - p) ^ 2) := by
  have : q - p ≠ 0 := (sub_pos.2 hpq).ne'
  unfold Qd; field_simp; ring

/-- `ϱ_p² ϱ_q² = |p - q|⁻⁴ (1 + Q²)⁻²`. -/
theorem rho_mul {p q : ℝ} (hpq : p < q) {x : ℝ × ℝ} (hx : 0 < x.1) :
    rho p x ^ 2 * rho q x ^ 2 = ((q - p) ^ 4)⁻¹ * G (Qd p q x) := by
  have h1 : 0 < q - p := sub_pos.2 hpq
  have h2 : 0 < x.1 ^ 2 + (x.2 - p) ^ 2 := by positivity
  have h3 : 0 < x.1 ^ 2 + (x.2 - q) ^ 2 := by positivity
  rw [G, one_add_Qd_sq hpq hx, rho, rho]
  field_simp

theorem F_explicit (Q : ℝ) : F Q = (1 - 6 * Q ^ 2 + Q ^ 4) / (1 + Q ^ 2) ^ 4 := by
  have h0 : (1 - Complex.I * Q : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hq : (0 : ℝ) < 1 + Q ^ 2 := by positivity
  have hq' : ((1 + Q ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  have hm : (1 - Complex.I * Q : ℂ) * (1 + Complex.I * Q) = ((1 + Q ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination -(Q : ℂ) ^ 2 * Complex.I_sq
  have h1 : ((1 - Complex.I * Q : ℂ) ^ 4)⁻¹
      = (((1 - 6 * Q ^ 2 + Q ^ 4) / (1 + Q ^ 2) ^ 4 : ℝ) : ℂ)
        + (((4 * Q - 4 * Q ^ 3) / (1 + Q ^ 2) ^ 4 : ℝ) : ℂ) * Complex.I := by
    have h2 : ((1 - Complex.I * Q : ℂ) ^ 4)⁻¹ = (1 + Complex.I * Q) ^ 4 / ((1 + Q ^ 2 : ℝ) : ℂ) ^ 4 := by
      rw [← hm]
      have h3 : (1 + Complex.I * Q : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
      field_simp
    have h4 : (1 + Complex.I * Q : ℂ) ^ 4 = (1 - 6 * (Q : ℂ) ^ 2 + (Q : ℂ) ^ 4) + (4 * Q - 4 * (Q : ℂ) ^ 3) * Complex.I := by
      linear_combination (6 * (Q : ℂ) ^ 2 + 4 * (Q : ℂ) ^ 3 * Complex.I + (Q : ℂ) ^ 4 * (Complex.I ^ 2 - 1)) * Complex.I_sq
    rw [h2, h4]
    push_cast
    ring
  rw [F, h1]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

/-- `cos 4ϑ (1 + Q²)⁻² = F(Q)`, where `ϑ` is the angle at which the segment between the two ends is seen. -/
theorem cos_ang {p q : ℝ} (hpq : p < q) {x : ℝ × ℝ} (hx : 0 < x.1) :
    cos (4 * (ang p x - ang q x)) * G (Qd p q x) = F (Qd p q x) := by
  have h1 : 0 < q - p := sub_pos.2 hpq
  set Q := Qd p q x with hQ
  have hq : (0 : ℝ) < 1 + Q ^ 2 := by positivity
  have hc : cos (ang p x - ang q x) ^ 2 = Q ^ 2 / (1 + Q ^ 2) := by
    set u := (x.2 - p) / x.1 with hu
    set v := (x.2 - q) / x.1 with hv
    have hu0 : (0 : ℝ) < 1 + u ^ 2 := by positivity
    have hv0 : (0 : ℝ) < 1 + v ^ 2 := by positivity
    have e1 : cos (ang p x - ang q x) = (1 + u * v) / (√(1 + u ^ 2) * √(1 + v ^ 2)) := by
      rw [cos_sub, ang, ang, ← hu, ← hv, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan]
      have := Real.sqrt_pos.2 hu0
      have := Real.sqrt_pos.2 hv0
      field_simp
    rw [e1, div_pow, mul_pow, Real.sq_sqrt hu0.le, Real.sq_sqrt hv0.le, hQ, one_add_Qd_sq hpq hx, hu, hv, Qd]
    have h2 : 0 < x.1 ^ 2 + (x.2 - p) ^ 2 := by positivity
    have h3 : 0 < x.1 ^ 2 + (x.2 - q) ^ 2 := by positivity
    field_simp
  have h4 : cos (4 * (ang p x - ang q x)) = 2 * (2 * cos (ang p x - ang q x) ^ 2 - 1) ^ 2 - 1 := by
    rw [← cos_two_mul, ← cos_two_mul]; congr 1; ring
  rw [h4, hc, F_explicit, G]
  field_simp
  ring

/-! ## The change of variables -/

/-- First spacelike coordinate on the hyperboloid, centred at `(z₀, y₀)`. -/
noncomputable def eta1 (z₀ y₀ : ℝ) (x : ℝ × ℝ) : ℝ := (x.1 ^ 2 + (x.2 - y₀) ^ 2 - z₀ ^ 2) / (2 * x.1 * z₀)

/-- Second spacelike coordinate. -/
noncomputable def eta2 (y₀ : ℝ) (x : ℝ × ℝ) : ℝ := (x.2 - y₀) / x.1

/-- The timelike coordinate. -/
noncomputable def tim (z₀ y₀ : ℝ) (x : ℝ × ℝ) : ℝ := (x.1 ^ 2 + (x.2 - y₀) ^ 2 + z₀ ^ 2) / (2 * x.1 * z₀)

/-- The coordinates in the plane, rotated by `(α, β)`. -/
noncomputable def Psi (z₀ y₀ α β : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (α * eta1 z₀ y₀ x + β * eta2 y₀ x, -β * eta1 z₀ y₀ x + α * eta2 y₀ x)

section Change

variable {z₀ y₀ α β : ℝ}

theorem tim_pos (hz : 0 < z₀) {x : ℝ × ℝ} (hx : 0 < x.1) : 0 < tim z₀ y₀ x := by unfold tim; positivity

theorem tim_sq (hz : 0 < z₀) {x : ℝ × ℝ} (hx : 0 < x.1) :
    tim z₀ y₀ x ^ 2 = 1 + eta1 z₀ y₀ x ^ 2 + eta2 y₀ x ^ 2 := by
  unfold tim eta1 eta2; field_simp; ring

theorem tim_sub (hz : 0 < z₀) {x : ℝ × ℝ} (hx : 0 < x.1) : tim z₀ y₀ x - eta1 z₀ y₀ x = z₀ / x.1 := by
  unfold tim eta1; field_simp; ring

theorem Psi_sq (h : α ^ 2 + β ^ 2 = 1) (x : ℝ × ℝ) :
    (Psi z₀ y₀ α β x).1 ^ 2 + (Psi z₀ y₀ α β x).2 ^ 2 = eta1 z₀ y₀ x ^ 2 + eta2 y₀ x ^ 2 := by
  simp only [Psi]; linear_combination (eta1 z₀ y₀ x ^ 2 + eta2 y₀ x ^ 2) * h

theorem sqrt_Psi (hz : 0 < z₀) (h : α ^ 2 + β ^ 2 = 1) {x : ℝ × ℝ} (hx : 0 < x.1) :
    √(1 + ((Psi z₀ y₀ α β x).1 ^ 2 + (Psi z₀ y₀ α β x).2 ^ 2)) = tim z₀ y₀ x := by
  rw [Psi_sq h, ← add_assoc, ← tim_sq hz hx, Real.sqrt_sq (tim_pos hz hx).le]

theorem hasFDerivAt_eta1 (hz : 0 < z₀) {x : ℝ × ℝ} (hx : 0 < x.1) :
    HasFDerivAt (eta1 z₀ y₀) (((x.1 ^ 2 - (x.2 - y₀) ^ 2 + z₀ ^ 2) / (2 * x.1 ^ 2 * z₀)) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + ((x.2 - y₀) / (x.1 * z₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  have p1 : HasFDerivAt (fun x : ℝ × ℝ => x.1 ^ 2) ((2 * x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
    have h : HasFDerivAt (fun x : ℝ × ℝ => x.1 ^ 2) _ x := (hasDerivAt_pow 2 x.1).comp_hasFDerivAt x h1
    simpa using h
  have p2 : HasFDerivAt (fun x : ℝ × ℝ => (x.2 - y₀) ^ 2) ((2 * (x.2 - y₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    have h0 := (hasDerivAt_pow 2 (x.2 - y₀)).comp_hasFDerivAt x (h2.sub_const y₀)
    have h : HasFDerivAt (fun x : ℝ × ℝ => (x.2 - y₀) ^ 2) _ x := h0
    simpa using h
  have h3 := (((p1.add p2).sub_const (z₀ ^ 2)).mul_const (2 * z₀)⁻¹).fun_mul
    ((hasDerivAt_inv hx.ne').comp_hasFDerivAt x h1)
  have h5 : HasFDerivAt (eta1 z₀ y₀) _ x := h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
    show eta1 z₀ y₀ w = (w.1 ^ 2 + (w.2 - y₀) ^ 2 - z₀ ^ 2) * (2 * z₀)⁻¹ * (w.1)⁻¹
    rw [eta1, mul_right_comm 2 w.1 z₀, div_eq_mul_inv, mul_inv]; ring)
  refine h5.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp
  field_simp
  ring

theorem hasFDerivAt_eta2 {x : ℝ × ℝ} (hx : 0 < x.1) :
    HasFDerivAt (eta2 y₀) ((-(x.2 - y₀) / x.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (1 / x.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  have h3 := (h2.sub_const y₀).fun_mul ((hasDerivAt_inv hx.ne').comp_hasFDerivAt x h1)
  have h4 : (fun x : ℝ × ℝ => (x.2 - y₀) * ((fun t => t⁻¹) ∘ fun x : ℝ × ℝ => x.1) x) = eta2 y₀ := by
    funext w; simp only [eta2, Function.comp_apply]; rw [div_eq_mul_inv]
  have h5 : HasFDerivAt (eta2 y₀) _ x := h4 ▸ h3
  refine h5.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp
  field_simp
  ring

/-- The derivative of the coordinates. -/
noncomputable def PsiD (z₀ y₀ α β : ℝ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![α * ((x.1 ^ 2 - (x.2 - y₀) ^ 2 + z₀ ^ 2) / (2 * x.1 ^ 2 * z₀)) + β * (-(x.2 - y₀) / x.1 ^ 2),
       α * ((x.2 - y₀) / (x.1 * z₀)) + β * (1 / x.1);
       -β * ((x.1 ^ 2 - (x.2 - y₀) ^ 2 + z₀ ^ 2) / (2 * x.1 ^ 2 * z₀)) + α * (-(x.2 - y₀) / x.1 ^ 2),
       -β * ((x.2 - y₀) / (x.1 * z₀)) + α * (1 / x.1)])

theorem hasFDerivAt_Psi (hz : 0 < z₀) {x : ℝ × ℝ} (hx : 0 < x.1) :
    HasFDerivAt (Psi z₀ y₀ α β) (PsiD z₀ y₀ α β x) x := by
  unfold PsiD
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h1 := hasFDerivAt_eta1 (y₀ := y₀) hz hx
  have h2 := hasFDerivAt_eta2 (y₀ := y₀) hx
  refine HasFDerivAt.prodMk (((h1.const_mul α).fun_add (h2.const_mul β)).congr_fderiv ?_)
    (((h1.const_mul (-β)).fun_add (h2.const_mul α)).congr_fderiv ?_)
  all_goals
    refine ContinuousLinearMap.ext fun v => ?_
    simp
    ring

theorem det_PsiD (hz : 0 < z₀) (h : α ^ 2 + β ^ 2 = 1) {x : ℝ × ℝ} (hx : 0 < x.1) :
    (PsiD z₀ y₀ α β x).det = tim z₀ y₀ x / x.1 ^ 2 := by
  have h1 : (PsiD z₀ y₀ α β x).det = (α ^ 2 + β ^ 2) * (tim z₀ y₀ x / x.1 ^ 2) := by
    simp only [PsiD, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of, tim]
    field_simp
    ring
  rw [h1, h, one_mul]

theorem Psi_injOn (hz : 0 < z₀) (h : α ^ 2 + β ^ 2 = 1) : InjOn (Psi z₀ y₀ α β) halfPlane := by
  intro x hx x' hx' hxx
  have hx0 : 0 < x.1 := hx
  have hx0' : 0 < x'.1 := hx'
  have e1 := congrArg Prod.fst hxx
  have e2 := congrArg Prod.snd hxx
  simp only [Psi] at e1 e2
  have a1 : eta1 z₀ y₀ x = eta1 z₀ y₀ x' := by
    linear_combination α * e1 - β * e2 - (eta1 z₀ y₀ x - eta1 z₀ y₀ x') * h
  have a2 : eta2 y₀ x = eta2 y₀ x' := by
    linear_combination β * e1 + α * e2 - (eta2 y₀ x - eta2 y₀ x') * h
  have a3 : tim z₀ y₀ x = tim z₀ y₀ x' := by
    have h1 := tim_sq (y₀ := y₀) hz hx0
    have h2 := tim_sq (y₀ := y₀) hz hx0'
    rw [a1, a2, ← h2] at h1
    exact (sq_eq_sq₀ (tim_pos hz hx0).le (tim_pos hz hx0').le).1 h1
  have a4 : x.1 = x'.1 := by
    have h1 := tim_sub (y₀ := y₀) hz hx0
    rw [a3, a1, tim_sub hz hx0', div_eq_div_iff hx0'.ne' hx0.ne'] at h1
    exact mul_left_cancel₀ hz.ne' h1
  refine Prod.ext a4 ?_
  unfold eta2 at a2
  rw [a4, div_left_inj' hx0'.ne'] at a2
  linarith

theorem Psi_image (hz : 0 < z₀) (h : α ^ 2 + β ^ 2 = 1) : Psi z₀ y₀ α β '' halfPlane = univ := by
  refine eq_univ_of_forall fun Y => ?_
  obtain ⟨u, hu⟩ : ∃ u, u = α * Y.1 - β * Y.2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = β * Y.1 + α * Y.2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = √(1 + u ^ 2 + v ^ 2) := ⟨_, rfl⟩
  have hT2 : T ^ 2 = 1 + u ^ 2 + v ^ 2 := by rw [hT]; exact Real.sq_sqrt (by positivity)
  have hT0 : 0 ≤ T := by rw [hT]; exact Real.sqrt_nonneg _
  have hD : 0 < T - u := by
    have : u < T := lt_of_pow_lt_pow_left₀ 2 hT0 (by nlinarith [sq_nonneg v])
    linarith
  obtain ⟨E, hE⟩ : ∃ E, E = T - u := ⟨_, rfl⟩
  rw [← hE] at hD
  have hx : 0 < z₀ / E := by positivity
  refine ⟨(z₀ / E, y₀ + z₀ / E * v), hx, ?_⟩
  have b1 : eta1 z₀ y₀ (z₀ / E, y₀ + z₀ / E * v) = u := by
    have : eta1 z₀ y₀ (z₀ / E, y₀ + z₀ / E * v) = (1 + v ^ 2 - E ^ 2) / (2 * E) := by
      simp only [eta1]; field_simp; ring
    rw [this, div_eq_iff (by positivity), hE]
    linear_combination -hT2
  have b2 : eta2 y₀ (z₀ / E, y₀ + z₀ / E * v) = v := by
    simp only [eta2]; field_simp; ring
  simp only [Psi, b1, b2]
  refine Prod.ext ?_ ?_
  · simp only [hu, hv]; linear_combination Y.1 * h
  · simp only [hu, hv]; linear_combination Y.2 * h

/-- **The change of variables**: `d²Y / (1 + |Y|²)^(1/2) = dz dy / z²`. -/
theorem integral_Psi (hz : 0 < z₀) (h : α ^ 2 + β ^ 2 = 1) (g : ℝ × ℝ → ℝ) :
    ∫ Y : ℝ × ℝ, g Y * (√(1 + (Y.1 ^ 2 + Y.2 ^ 2)))⁻¹ = ∫ x in halfPlane, g (Psi z₀ y₀ α β x) * (x.1 ^ 2)⁻¹ := by
  have hc := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (ℝ × ℝ)) measurableSet_halfPlane
    (fun x hx => (hasFDerivAt_Psi (y₀ := y₀) (α := α) (β := β) hz hx).hasFDerivWithinAt) (Psi_injOn hz h)
    (fun Y : ℝ × ℝ => g Y * (√(1 + (Y.1 ^ 2 + Y.2 ^ 2)))⁻¹)
  rw [Psi_image hz h, Measure.restrict_univ] at hc
  rw [hc]
  refine setIntegral_congr_fun measurableSet_halfPlane fun x hx => ?_
  have hx0 : 0 < x.1 := hx
  have hT := tim_pos (y₀ := y₀) hz hx0
  simp only [smul_eq_mul]
  rw [sqrt_Psi hz h hx0, det_PsiD hz h hx0, abs_of_pos (by positivity)]
  field_simp

theorem integrableOn_Psi (hz : 0 < z₀) (h : α ^ 2 + β ^ 2 = 1) {g : ℝ × ℝ → ℝ}
    (hg : Integrable fun Y : ℝ × ℝ => g Y * (√(1 + (Y.1 ^ 2 + Y.2 ^ 2)))⁻¹) :
    IntegrableOn (fun x => g (Psi z₀ y₀ α β x) * (x.1 ^ 2)⁻¹) halfPlane := by
  have hc := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume : Measure (ℝ × ℝ)) measurableSet_halfPlane
    (fun x hx => (hasFDerivAt_Psi (y₀ := y₀) (α := α) (β := β) hz hx).hasFDerivWithinAt) (Psi_injOn hz h)
    (fun Y : ℝ × ℝ => g Y * (√(1 + (Y.1 ^ 2 + Y.2 ^ 2)))⁻¹)).1 (by rw [Psi_image hz h]; exact hg.integrableOn)
  refine hc.congr_fun (fun x hx => ?_) measurableSet_halfPlane
  have hx0 : 0 < x.1 := hx
  have hT := tim_pos (y₀ := y₀) hz hx0
  simp only [smul_eq_mul]
  rw [sqrt_Psi hz h hx0, det_PsiD hz h hx0, abs_of_pos (by positivity)]
  field_simp

end Change

/-! ## The crossing point of two geodesics -/

theorem exists_angle {s c : ℝ} (h : s ^ 2 + c ^ 2 = 1) : ∃ φ : ℝ, sin φ = s ∧ cos φ = c := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have h1 : 1 - c ^ 2 = s ^ 2 := by linarith
  rcases le_total 0 s with hs | hs
  · exact ⟨arccos c, by rw [Real.sin_arccos, h1, Real.sqrt_sq hs], Real.cos_arccos hc1 hc2⟩
  · refine ⟨-arccos c, ?_, by rw [cos_neg, Real.cos_arccos hc1 hc2]⟩
    rw [sin_neg, Real.sin_arccos, h1, ← neg_sq, Real.sqrt_sq (by linarith)]; ring

/-- In the interlaced order `B < A < C < D` the geodesics with the ends `B, C` and `A, D` cross. In the coordinates centred
at the crossing point their distance functions are `Y₁` and `Y₁ sin φ + Y₂ cos φ` with `cos φ ≠ 0`. -/
theorem crossing {A B C D : ℝ} (h1 : B < A) (h2 : A < C) (h3 : C < D) :
    ∃ z₀ y₀ α β φ : ℝ, 0 < z₀ ∧ α ^ 2 + β ^ 2 = 1 ∧ cos φ ≠ 0 ∧
      |cos φ| = 2 * √((A - B) * (D - B) * (C - A) * (D - C)) / ((C - B) * (D - A)) ∧
      (∀ x : ℝ × ℝ, 0 < x.1 → Qd B C x = (Psi z₀ y₀ α β x).1) ∧
      ∀ x : ℝ × ℝ, 0 < x.1 → Qd A D x = (Psi z₀ y₀ α β x).1 * sin φ + (Psi z₀ y₀ α β x).2 * cos φ := by
  have hAB : 0 < A - B := sub_pos.2 h1
  have hCA : 0 < C - A := sub_pos.2 h2
  have hDC : 0 < D - C := sub_pos.2 h3
  have hDB : 0 < D - B := by linarith
  have hCB : 0 < C - B := by linarith
  have hDA : 0 < D - A := by linarith
  have hS : 0 < A + D - B - C := by linarith
  have hN : 0 < (A - B) * (D - B) * (C - A) * (D - C) := by positivity
  obtain ⟨n, hn⟩ : ∃ n, n = √((A - B) * (D - B) * (C - A) * (D - C)) := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; exact Real.sqrt_pos.2 hN
  have hn2 : n ^ 2 = (A - B) * (D - B) * (C - A) * (D - C) := by rw [hn]; exact Real.sq_sqrt hN.le
  obtain ⟨z₀, hz⟩ : ∃ z₀, z₀ = n / (A + D - B - C) := ⟨_, rfl⟩
  obtain ⟨y₀, hy⟩ : ∃ y₀, y₀ = (A * D - B * C) / (A + D - B - C) := ⟨_, rfl⟩
  have hz0 : 0 < z₀ := by rw [hz]; positivity
  have r1 : z₀ ^ 2 = -((y₀ - B) * (y₀ - C)) := by
    rw [hz, hy, div_pow, hn2]; field_simp; ring
  have r2 : z₀ ^ 2 = -((y₀ - A) * (y₀ - D)) := by
    rw [hz, hy, div_pow, hn2]; field_simp; ring
  have u1 : (2 * z₀ / (C - B)) ^ 2 + ((2 * y₀ - B - C) / (C - B)) ^ 2 = 1 := by
    field_simp; linear_combination 4 * r1
  have u2 : (2 * z₀ / (D - A)) ^ 2 + ((2 * y₀ - A - D) / (D - A)) ^ 2 = 1 := by
    field_simp; linear_combination 4 * r2
  obtain ⟨φ, hs, hc⟩ := exists_angle
    (s := 2 * z₀ / (C - B) * (2 * z₀ / (D - A)) + (2 * y₀ - B - C) / (C - B) * ((2 * y₀ - A - D) / (D - A)))
    (c := 2 * z₀ / (C - B) * ((2 * y₀ - A - D) / (D - A)) - (2 * y₀ - B - C) / (C - B) * (2 * z₀ / (D - A)))
    (by linear_combination ((2 * z₀ / (D - A)) ^ 2 + ((2 * y₀ - A - D) / (D - A)) ^ 2) * u1 + u2)
  have hc' : cos φ = -(2 * n / ((C - B) * (D - A))) := by
    rw [hc, hz]; field_simp; ring
  refine ⟨z₀, y₀, 2 * z₀ / (C - B), (2 * y₀ - B - C) / (C - B), φ, hz0, u1, ?_, ?_, ?_, ?_⟩
  · rw [hc']; exact neg_ne_zero.2 (by positivity)
  · rw [hc', abs_neg, abs_of_pos (by positivity), hn]
  · intro x hx
    simp only [Psi, Qd, eta1, eta2]
    field_simp
    linear_combination r1
  · intro x hx
    have e : Qd A D x = 2 * z₀ / (D - A) * eta1 z₀ y₀ x + (2 * y₀ - A - D) / (D - A) * eta2 y₀ x := by
      simp only [Qd, eta1, eta2]
      field_simp
      linear_combination r2
    rw [e, hs, hc]
    simp only [Psi]
    linear_combination -(2 * z₀ / (D - A) * eta1 z₀ y₀ x + (2 * y₀ - A - D) / (D - A) * eta2 y₀ x) * u1

/-! ## The integral over the half plane -/

theorem kernel_pointwise {A B C D : ℝ} (hAD : A < D) (hBC : B < C) {x : ℝ × ℝ} (hx : 0 < x.1) :
    rho A x ^ 2 * rho D x ^ 2 * (rho B x ^ 2 * rho C x ^ 2) * cos (4 * (ang B x - ang C x)) * (x.1 ^ 2)⁻¹
      = ((C - B) ^ 4 * (D - A) ^ 4)⁻¹ * (F (Qd B C x) * G (Qd A D x) * (x.1 ^ 2)⁻¹) := by
  rw [rho_mul hAD hx, rho_mul hBC hx, ← cos_ang hBC hx, mul_inv]; ring

/-- **From eq. (25) to eq. (26).** For `B < A < C < D` the integral over the half plane is `K φ / (|B-C|⁴ |A-D|⁴)`. -/
theorem kernelJ_eq {A B C D : ℝ} (h1 : B < A) (h2 : A < C) (h3 : C < D) :
    ∃ φ : ℝ, cos φ ≠ 0 ∧ |cos φ| = 2 * √((A - B) * (D - B) * (C - A) * (D - C)) / ((C - B) * (D - A)) ∧
      kernelJ A B C D = ((C - B) ^ 4 * (D - A) ^ 4)⁻¹ * K φ := by
  obtain ⟨z₀, y₀, α, β, φ, hz, hab, hφ, hφ', q1, q2⟩ := crossing h1 h2 h3
  refine ⟨φ, hφ, hφ', ?_⟩
  rw [K, integral_Psi (y₀ := y₀) hz hab (fun Y => F Y.1 * G (Y.1 * sin φ + Y.2 * cos φ)), ← integral_const_mul, kernelJ]
  refine setIntegral_congr_fun measurableSet_halfPlane fun x hx => ?_
  have hx0 : 0 < x.1 := hx
  rw [kernel_pointwise (h2.trans h3) (h1.trans h2) hx0, q1 x hx0, q2 x hx0]

/-- The lower bound of Section 6 for four points in the interlaced order. -/
theorem kernelJ_lower {A B C D : ℝ} (h1 : B < A) (h2 : A < C) (h3 : C < D) :
    ((C - B) ^ 4 * (D - A) ^ 4)⁻¹ * (π * (11 * log 2 - 91 / 12)) ≤ kernelJ A B C D := by
  obtain ⟨φ, hφ, _, h⟩ := kernelJ_eq h1 h2 h3
  rw [h]
  refine mul_le_mul_of_nonneg_left (K_lower_bound hφ).2 (inv_nonneg.2 ?_)
  have : 0 < C - B := by linarith
  have : 0 < D - A := by linarith
  positivity

/-! ## The dominating function -/

/-- The product of the four squares with the measure factor. It dominates every integrand below. -/
noncomputable def dom (A B C D : ℝ) (x : ℝ × ℝ) : ℝ :=
  rho A x ^ 2 * rho D x ^ 2 * (rho B x ^ 2 * rho C x ^ 2) * (x.1 ^ 2)⁻¹

theorem integrable_GG {φ : ℝ} (hφ : cos φ ≠ 0) :
    Integrable (fun Y : ℝ × ℝ => G Y.1 * G (Y.1 * sin φ + Y.2 * cos φ)) ∧
      ∫ Y : ℝ × ℝ, G Y.1 * G (Y.1 * sin φ + Y.2 * cos φ) = (∫ z, G z) ^ 2 * |cos φ|⁻¹ := by
  have hc : Continuous fun Y : ℝ × ℝ => G Y.1 * G (Y.1 * sin φ + Y.2 * cos φ) := by
    have := continuous_G
    fun_prop
  have hG : ∀ y : ℝ, Integrable fun z : ℝ => G (y * sin φ + z * cos φ) := fun y =>
    (integrable_G.comp_add_left (y * sin φ)).comp_mul_right' hφ
  have hv : ∀ y : ℝ, ∫ z : ℝ, G y * G (y * sin φ + z * cos φ) = G y * (|cos φ|⁻¹ * ∫ z, G z) := by
    intro y
    rw [integral_const_mul, Measure.integral_comp_mul_right (fun z => G (y * sin φ + z)) (cos φ), smul_eq_mul,
      integral_add_left_eq_self G (y * sin φ), abs_inv]
  have hi : Integrable (fun Y : ℝ × ℝ => G Y.1 * G (Y.1 * sin φ + Y.2 * cos φ)) ((volume : Measure ℝ).prod volume) := by
    rw [integrable_prod_iff hc.aestronglyMeasurable]
    constructor
    · exact Filter.Eventually.of_forall fun y => (hG y).const_mul (G y)
    · have : ∀ y : ℝ, ∫ z : ℝ, ‖G y * G (y * sin φ + z * cos φ)‖ = G y * (|cos φ|⁻¹ * ∫ z, G z) := by
        intro y
        rw [← hv y]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        exact Real.norm_of_nonneg (mul_pos (G_pos _) (G_pos _)).le
      simp_rw [this]
      exact integrable_G.mul_const _
  refine ⟨by rw [Measure.volume_eq_prod]; exact hi, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  simp_rw [hv]
  rw [integral_mul_const]; ring

/-- For `B < A < C < D` the dominating function is integrable, with an explicit bound. -/
theorem dom_bound {A B C D : ℝ} (h1 : B < A) (h2 : A < C) (h3 : C < D) :
    IntegrableOn (dom A B C D) halfPlane ∧ ∫ x in halfPlane, dom A B C D x ≤
      ((C - B) ^ 4 * (D - A) ^ 4)⁻¹
        * ((∫ z, G z) ^ 2 * (2 * √((A - B) * (D - B) * (C - A) * (D - C)) / ((C - B) * (D - A)))⁻¹) := by
  obtain ⟨z₀, y₀, α, β, φ, hz, hab, hφ, hφ', q1, q2⟩ := crossing h1 h2 h3
  obtain ⟨g1, g2⟩ := integrable_GG hφ
  have hsq : ∀ Y : ℝ × ℝ, (√(1 + (Y.1 ^ 2 + Y.2 ^ 2)))⁻¹ ≤ 1 := fun Y =>
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg Y.1, sq_nonneg Y.2]))
  have hle : ∀ Y : ℝ × ℝ, G Y.1 * G (Y.1 * sin φ + Y.2 * cos φ) * (√(1 + (Y.1 ^ 2 + Y.2 ^ 2)))⁻¹
      ≤ G Y.1 * G (Y.1 * sin φ + Y.2 * cos φ) := fun Y =>
    mul_le_of_le_one_right (mul_pos (G_pos _) (G_pos _)).le (hsq Y)
  have g3 : Integrable fun Y : ℝ × ℝ => G Y.1 * G (Y.1 * sin φ + Y.2 * cos φ) * (√(1 + (Y.1 ^ 2 + Y.2 ^ 2)))⁻¹ := by
    refine g1.mono' (g1.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))) ?_
    refine Filter.Eventually.of_forall fun Y => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (mul_pos (G_pos _) (G_pos _)).le (inv_nonneg.2 (Real.sqrt_nonneg _)))]
    exact hle Y
  have hpt : ∀ x ∈ halfPlane, ((C - B) ^ 4 * (D - A) ^ 4)⁻¹
      * (G (Psi z₀ y₀ α β x).1 * G ((Psi z₀ y₀ α β x).1 * sin φ + (Psi z₀ y₀ α β x).2 * cos φ) * (x.1 ^ 2)⁻¹)
      = dom A B C D x := by
    intro x hx
    have hx0 : 0 < x.1 := hx
    rw [← q2 x hx0, ← q1 x hx0, dom, rho_mul (h2.trans h3) hx0, rho_mul (h1.trans h2) hx0, mul_inv]; ring
  have hCB : 0 < C - B := by linarith
  have hDA : 0 < D - A := by linarith
  constructor
  · have g4 : IntegrableOn (fun x => ((C - B) ^ 4 * (D - A) ^ 4)⁻¹ * (G (Psi z₀ y₀ α β x).1
        * G ((Psi z₀ y₀ α β x).1 * sin φ + (Psi z₀ y₀ α β x).2 * cos φ) * (x.1 ^ 2)⁻¹)) halfPlane := (integrableOn_Psi (y₀ := y₀) hz hab (g := fun Y => G Y.1 * G (Y.1 * sin φ + Y.2 * cos φ)) g3).const_mul
      ((C - B) ^ 4 * (D - A) ^ 4)⁻¹
    exact IntegrableOn.congr_fun g4 hpt measurableSet_halfPlane
  · rw [← setIntegral_congr_fun measurableSet_halfPlane hpt, integral_const_mul,
      ← integral_Psi (y₀ := y₀) hz hab (fun Y => G Y.1 * G (Y.1 * sin φ + Y.2 * cos φ)), ← hφ', ← g2]
    exact mul_le_mul_of_nonneg_left (integral_mono g3 g1 hle) (by positivity)

end HRT
