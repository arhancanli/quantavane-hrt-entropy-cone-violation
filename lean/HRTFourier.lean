import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The positivity step of Section 6

`K φ` is the integral (26) of the paper over the plane, in coordinates with `e = (1, 0)` and `e' = (sin φ, cos φ)`:
`K φ = ∫ F(Y·e) (1 + (Y·e')²)⁻² (1 + |Y|²)^(-1/2) d²Y`, `F(Q) = Re (1 - iQ)⁻⁴`.

`K_pos`: `K φ > 0` whenever `cos φ ≠ 0`. `K_mono`: `K` grows with `|sin φ|`, so `K 0 ≤ K φ`.

The proof is that of the paper with one change: `(1 + |Y|²)^(-1/2)` is written as an integral of Gaussians instead of its
two-dimensional Fourier transform. All factors are then integrals of cosines with nonnegative weights.
-/

open MeasureTheory Set Real

namespace HRT

/-- `F(Q) = Re (1 - iQ)⁻⁴`. -/
noncomputable def F (Q : ℝ) : ℝ := (((1 - Complex.I * Q) ^ 4)⁻¹ : ℂ).re

/-- `(1 + Q²)⁻²`. -/
noncomputable def G (Q : ℝ) : ℝ := ((1 + Q ^ 2) ^ 2)⁻¹

/-- The integral (26) of the paper. -/
noncomputable def K (φ : ℝ) : ℝ :=
  ∫ Y : ℝ × ℝ, F Y.1 * G (Y.1 * sin φ + Y.2 * cos φ) * (√(1 + (Y.1 ^ 2 + Y.2 ^ 2)))⁻¹

/-! ## One-dimensional transforms -/

theorem integrable_pow_exp (n : ℕ) : IntegrableOn (fun k : ℝ => k ^ n * exp (-k)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  refine h.congr_fun (fun k _ => ?_) measurableSet_Ioi
  simp [mul_comm]

theorem norm_pow_mul_cexp (n : ℕ) (Q : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ‖(k : ℂ) ^ n * Complex.exp (-(1 - Complex.I * Q) * k)‖ = k ^ n * exp (-k) := by
  rw [norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk]
  congr 2
  simp

theorem integrable_pow_cexp (n : ℕ) (Q : ℝ) :
    IntegrableOn (fun k : ℝ => (k : ℂ) ^ n * Complex.exp (-(1 - Complex.I * Q) * k)) (Ioi 0) := by
  refine Integrable.mono' (integrable_pow_exp n) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun k hk => le_of_eq ?_
  exact norm_pow_mul_cexp n Q (le_of_lt hk)

/-- `∫₀^∞ kⁿ e^(-(1 - iQ)k) dk = n! (1 - iQ)⁻ⁿ⁻¹`, by induction with one integration by parts. -/
theorem laplace_complex (Q : ℝ) (n : ℕ) :
    ∫ k in Ioi (0 : ℝ), (k : ℂ) ^ n * Complex.exp (-(1 - Complex.I * Q) * k)
      = (n.factorial : ℂ) * ((1 - Complex.I * Q) ^ (n + 1))⁻¹ := by
  have hr0 : (1 - Complex.I * Q : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  induction n with
  | zero =>
    have h := integral_exp_mul_complex_Ioi (a := -(1 - Complex.I * Q)) (by simp) 0
    simp only [pow_zero, one_mul, Nat.factorial, Nat.cast_one, zero_add, pow_one]
    rw [h]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [neg_div_neg_eq, one_div]
  | succ n ih =>
    have hd : ∀ k ∈ Ici (0 : ℝ), HasDerivAt
        (fun k : ℝ => (k : ℂ) ^ (n + 1) * Complex.exp (-(1 - Complex.I * Q) * k))
        ((n + 1 : ℂ) * ((k : ℂ) ^ n * Complex.exp (-(1 - Complex.I * Q) * k))
          + -(1 - Complex.I * Q) * ((k : ℂ) ^ (n + 1) * Complex.exp (-(1 - Complex.I * Q) * k))) k := by
      intro k _
      have h1 : HasDerivAt (fun z : ℂ => z ^ (n + 1) * Complex.exp (-(1 - Complex.I * Q) * z))
          (((n + 1 : ℕ) : ℂ) * (k : ℂ) ^ n * Complex.exp (-(1 - Complex.I * Q) * k)
            + (k : ℂ) ^ (n + 1) * (Complex.exp (-(1 - Complex.I * Q) * k) * (-(1 - Complex.I * Q) * 1))) (k : ℂ) := by
        have := (hasDerivAt_pow (n + 1) (k : ℂ)).fun_mul
          (((hasDerivAt_id (k : ℂ)).const_mul (-(1 - Complex.I * Q))).cexp)
        simpa using this
      have h2 := h1.comp_ofReal
      convert h2 using 1
      push_cast; ring
    have hi := ((integrable_pow_cexp n Q).const_mul (n + 1 : ℂ))
    have hi' := ((integrable_pow_cexp (n + 1) Q).const_mul (-(1 - Complex.I * Q)))
    have ht : Filter.Tendsto (fun k : ℝ => (k : ℂ) ^ (n + 1) * Complex.exp (-(1 - Complex.I * Q) * k))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with k hk
      exact (norm_pow_mul_cexp (n + 1) Q hk).symm
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hi.add hi') ht
    rw [integral_add hi hi', integral_const_mul, integral_const_mul, ih] at h
    simp only [Complex.ofReal_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero] at h
    have h3 : (1 - Complex.I * Q : ℂ) * ∫ k in Ioi (0 : ℝ), (k : ℂ) ^ (n + 1) * Complex.exp (-(1 - Complex.I * Q) * k)
        = (n + 1 : ℂ) * ((n.factorial : ℂ) * ((1 - Complex.I * Q) ^ (n + 1))⁻¹) := by linear_combination -h
    apply mul_left_cancel₀ hr0
    have e1 : ((1 - Complex.I * Q : ℂ) ^ (n + 1 + 1))⁻¹ = ((1 - Complex.I * Q) ^ (n + 1))⁻¹ * (1 - Complex.I * Q)⁻¹ := by
      rw [pow_succ, mul_inv]
    have e2 : (1 - Complex.I * Q : ℂ) * (1 - Complex.I * Q)⁻¹ = 1 := mul_inv_cancel₀ hr0
    rw [h3, Nat.factorial_succ, e1, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linear_combination (-((n + 1 : ℂ) * (n.factorial : ℂ) * ((1 - Complex.I * Q) ^ (n + 1))⁻¹)) * e2

/-- `∫₀^∞ kⁿ e⁻ᵏ cos(kQ) dk = n! Re (1 - iQ)⁻ⁿ⁻¹`. -/
theorem laplace_cos (n : ℕ) (Q : ℝ) :
    ∫ k in Ioi (0 : ℝ), k ^ n * exp (-k) * cos (k * Q)
      = (n.factorial : ℝ) * (((1 - Complex.I * Q) ^ (n + 1))⁻¹ : ℂ).re := by
  let fc : ℝ → ℂ := fun k => (k : ℂ) ^ n * Complex.exp (-(1 - Complex.I * Q) * k)
  have hfc : ∀ k : ℝ, fc k = ((k ^ n * exp (-k) * cos (k * Q) : ℝ) : ℂ)
      + ((k ^ n * exp (-k) * sin (k * Q) : ℝ) : ℂ) * Complex.I := by
    intro k
    have : -(1 - Complex.I * Q) * k = ((-k : ℝ) : ℂ) + ((k * Q : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [fc]
    rw [this, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have h1 : ∫ k in Ioi (0 : ℝ), k ^ n * exp (-k) * cos (k * Q) = (∫ k in Ioi (0 : ℝ), fc k).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (integrable_pow_cexp n Q)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    show _ = (fc k).re
    rw [hfc k]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  rw [h1, show (∫ k in Ioi (0 : ℝ), fc k) = _ from laplace_complex Q n, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]

/-- The weight of `F`. -/
noncomputable def wF (k : ℝ) : ℝ := k ^ 3 * exp (-k) / 6

/-- The weight of `G`. -/
noncomputable def wG (k : ℝ) : ℝ := (1 + k) * exp (-k) / 2

theorem wF_pos {k : ℝ} (hk : 0 < k) : 0 < wF k := by unfold wF; positivity
theorem wG_pos {k : ℝ} (hk : 0 < k) : 0 < wG k := by unfold wG; positivity

theorem continuous_wF : Continuous wF := by unfold wF; fun_prop
theorem continuous_wG : Continuous wG := by unfold wG; fun_prop

theorem integrable_wF : IntegrableOn wF (Ioi 0) := (integrable_pow_exp 3).div_const 6

theorem integrable_wG : IntegrableOn wG (Ioi 0) := by
  have h := ((integrable_pow_exp 0).add (integrable_pow_exp 1)).div_const 2
  refine h.congr (Filter.Eventually.of_forall fun k => ?_)
  simp only [Pi.add_apply, wG]; ring

theorem integrable_mul_cos {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (Q : ℝ) :
    IntegrableOn (fun k => f k * cos (k * Q)) (Ioi 0) := by
  refine Integrable.mono' hf.norm (hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  refine Filter.Eventually.of_forall fun k => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

/-- `F` is a cosine integral with nonnegative weight: the first transform of Section 6. -/
theorem F_eq (Q : ℝ) : F Q = ∫ k in Ioi (0 : ℝ), wF k * cos (k * Q) := by
  have h := laplace_cos 3 Q
  have : ∀ k : ℝ, wF k * cos (k * Q) = 1 / 6 * (k ^ 3 * exp (-k) * cos (k * Q)) := by intro k; unfold wF; ring
  simp_rw [this]
  rw [integral_const_mul, h, F, show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]]
  show (((1 - Complex.I * Q) ^ 4)⁻¹ : ℂ).re = 1 / 6 * (6 * (((1 - Complex.I * Q) ^ 4)⁻¹ : ℂ).re)
  ring

/-- `(1 + Q²)⁻²` is a cosine integral with nonnegative weight: the second transform of Section 6. -/
theorem G_eq (Q : ℝ) : G Q = ∫ k in Ioi (0 : ℝ), wG k * cos (k * Q) := by
  have h0 := laplace_cos 0 Q
  have h1 := laplace_cos 1 Q
  have : ∀ k : ℝ, wG k * cos (k * Q) = 1 / 2 * (k ^ 0 * exp (-k) * cos (k * Q) + k ^ 1 * exp (-k) * cos (k * Q)) := by
    intro k; unfold wG; ring
  simp_rw [this]
  rw [integral_const_mul, integral_add (integrable_mul_cos (integrable_pow_exp 0) Q)
    (integrable_mul_cos (integrable_pow_exp 1) Q), h0, h1, G]
  have hQ : (1 + Q ^ 2) ≠ 0 := by positivity
  have hre : ((1 - Complex.I * Q : ℂ)⁻¹).re = 1 / (1 + Q ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply]; simp [pow_two]
  have him : ((1 - Complex.I * Q : ℂ)⁻¹).im = Q / (1 + Q ^ 2) := by
    rw [Complex.inv_im, Complex.normSq_apply]; simp [pow_two]
  have hre2 : (((1 - Complex.I * Q : ℂ) ^ (1 + 1))⁻¹).re
      = 1 / (1 + Q ^ 2) * (1 / (1 + Q ^ 2)) - Q / (1 + Q ^ 2) * (Q / (1 + Q ^ 2)) := by
    rw [pow_succ, pow_one, mul_inv, Complex.mul_re, hre, him]
  rw [hre2, zero_add, pow_one, hre]
  simp only [Nat.factorial, Nat.cast_one, mul_one, zero_add]
  field_simp
  ring

theorem G_pos (Q : ℝ) : 0 < G Q := by unfold G; positivity

theorem continuous_G : Continuous G := by
  unfold G
  exact Continuous.inv₀ (by fun_prop) fun Q => by positivity

theorem continuous_F : Continuous F := by
  unfold F
  refine Complex.continuous_re.comp (Continuous.inv₀ (by fun_prop) fun Q => pow_ne_zero _ fun h => ?_)
  have := congrArg Complex.re h
  simp at this

/-- `|F| ≤ G`. -/
theorem abs_F_le (Q : ℝ) : |F Q| ≤ G Q := by
  unfold F G
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_inv, norm_pow]
  congr 1
  have : ‖(1 - Complex.I * Q : ℂ)‖ ^ 2 = 1 + Q ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [← this]; ring

theorem integrable_G : Integrable G := by
  refine Integrable.mono' integrable_inv_one_add_sq continuous_G.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun Q => ?_
  rw [Real.norm_of_nonneg (G_pos Q).le]
  unfold G
  exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg Q, sq_nonneg (Q ^ 2)])

theorem integrable_F : Integrable F :=
  integrable_G.mono' continuous_F.aestronglyMeasurable (Filter.Eventually.of_forall abs_F_le)

/-! ## Gaussians -/

theorem integrable_gauss {s : ℝ} (hs : 0 < s) : Integrable fun y : ℝ => exp (-s * y ^ 2) := integrable_exp_neg_mul_sq hs

theorem gauss_cos {s : ℝ} (hs : 0 < s) (p : ℝ) :
    ∫ y : ℝ, cos (p * y) * exp (-s * y ^ 2) = √(π / s) * exp (-p ^ 2 / (4 * s)) := by
  have h := fourierIntegral_gaussian (b := (s : ℂ)) (by simpa using hs) (p : ℂ)
  let fc : ℝ → ℂ := fun x => Complex.exp (Complex.I * p * x) * Complex.exp (-(s : ℂ) * x ^ 2)
  have hfc : ∀ x : ℝ, fc x = ((cos (p * x) * exp (-s * x ^ 2) : ℝ) : ℂ)
      + ((sin (p * x) * exp (-s * x ^ 2) : ℝ) : ℂ) * Complex.I := by
    intro x
    simp only [fc]
    rw [show Complex.I * p * x = ((p * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      show -(s : ℂ) * x ^ 2 = ((-s * x ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast; ring
  have hint : Integrable fc := by
    refine Integrable.mono' (integrable_gauss hs) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine Filter.Eventually.of_forall fun x => le_of_eq ?_
    simp only [fc]
    rw [show Complex.I * p * x = ((p * x : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, show -(s : ℂ) * x ^ 2 = ((-s * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  have h1 : ∫ y : ℝ, cos (p * y) * exp (-s * y ^ 2) = (∫ y : ℝ, fc y).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only [Complex.reCLM_apply]
    rw [hfc k]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  have h2 : ((π : ℂ) / s) ^ (1 / 2 : ℂ) * Complex.exp (-(p : ℂ) ^ 2 / (4 * s))
      = ((√(π / s) * exp (-p ^ 2 / (4 * s)) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [h1, show (∫ y : ℝ, fc y) = _ from h, h2, Complex.ofReal_re]

theorem gauss_sin {s : ℝ} (p : ℝ) : ∫ y : ℝ, sin (p * y) * exp (-s * y ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun y : ℝ => sin (p * y) * exp (-s * y ^ 2)) volume
  have h2 : ∀ y : ℝ, sin (p * -y) * exp (-s * (-y) ^ 2) = -(sin (p * y) * exp (-s * y ^ 2)) := by
    intro y; rw [mul_neg, sin_neg, neg_sq]; ring
  simp_rw [h2, integral_neg] at h
  linarith

theorem integrable_bdd_gauss {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} (hf : Continuous f) (h1 : ∀ y, |f y| ≤ 1) :
    Integrable fun y : ℝ => f y * exp (-s * y ^ 2) := by
  refine Integrable.mono' (integrable_gauss hs) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine Filter.Eventually.of_forall fun y => ?_
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_left (exp_pos _).le (h1 y)

theorem integrable_gauss2 {s : ℝ} (hs : 0 < s) :
    Integrable (fun Y : ℝ × ℝ => exp (-s * (Y.1 ^ 2 + Y.2 ^ 2))) := by
  rw [Measure.volume_eq_prod]
  refine ((integrable_gauss hs).mul_prod (integrable_gauss hs)).congr (Filter.Eventually.of_forall fun Y => ?_)
  simp only [← exp_add]; congr 1; ring

/-- The Gaussian of the plane against `cos (p·Y)`. -/
theorem plane_gauss {s : ℝ} (hs : 0 < s) (p q : ℝ) :
    ∫ Y : ℝ × ℝ, cos (p * Y.1 + q * Y.2) * exp (-s * (Y.1 ^ 2 + Y.2 ^ 2)) = π / s * exp (-(p ^ 2 + q ^ 2) / (4 * s)) := by
  have hpt : ∀ Y : ℝ × ℝ, cos (p * Y.1 + q * Y.2) * exp (-s * (Y.1 ^ 2 + Y.2 ^ 2))
      = (cos (p * Y.1) * exp (-s * Y.1 ^ 2)) * (cos (q * Y.2) * exp (-s * Y.2 ^ 2))
        - (sin (p * Y.1) * exp (-s * Y.1 ^ 2)) * (sin (q * Y.2) * exp (-s * Y.2 ^ 2)) := by
    intro Y
    rw [cos_add, mul_add, exp_add]; ring
  simp_rw [hpt]
  have c1 : ∀ p : ℝ, Integrable fun y : ℝ => cos (p * y) * exp (-s * y ^ 2) := fun p =>
    integrable_bdd_gauss hs (by fun_prop) fun y => abs_cos_le_one _
  have c2 : ∀ p : ℝ, Integrable fun y : ℝ => sin (p * y) * exp (-s * y ^ 2) := fun p =>
    integrable_bdd_gauss hs (by fun_prop) fun y => abs_sin_le_one _
  rw [Measure.volume_eq_prod, integral_sub ((c1 p).mul_prod (c1 q)) ((c2 p).mul_prod (c2 q)),
    integral_prod_mul (fun y : ℝ => cos (p * y) * exp (-s * y ^ 2)) (fun y : ℝ => cos (q * y) * exp (-s * y ^ 2)),
    integral_prod_mul (fun y : ℝ => sin (p * y) * exp (-s * y ^ 2)) (fun y : ℝ => sin (q * y) * exp (-s * y ^ 2)),
    gauss_cos hs, gauss_cos hs, gauss_sin, zero_mul, sub_zero]
  have : √(π / s) * √(π / s) = π / s := Real.mul_self_sqrt (by positivity)
  calc _ = (√(π / s) * √(π / s)) * (exp (-p ^ 2 / (4 * s)) * exp (-q ^ 2 / (4 * s))) := by ring
    _ = _ := by rw [this, ← exp_add]; congr 2; ring

/-- The product of the two cosines against the Gaussian. It is positive and grows with `|sin φ|`. -/
theorem two_cos_gauss {s : ℝ} (hs : 0 < s) (φ k k' : ℝ) :
    ∫ Y : ℝ × ℝ, cos (k * Y.1) * cos (k' * (Y.1 * sin φ + Y.2 * cos φ)) * exp (-s * (Y.1 ^ 2 + Y.2 ^ 2))
      = π / s * exp (-(k ^ 2 + k' ^ 2) / (4 * s)) * cosh (k * k' * sin φ / (2 * s)) := by
  have hpt : ∀ Y : ℝ × ℝ, cos (k * Y.1) * cos (k' * (Y.1 * sin φ + Y.2 * cos φ)) * exp (-s * (Y.1 ^ 2 + Y.2 ^ 2))
      = 1 / 2 * (cos ((k + k' * sin φ) * Y.1 + (k' * cos φ) * Y.2) * exp (-s * (Y.1 ^ 2 + Y.2 ^ 2))
        + cos ((k - k' * sin φ) * Y.1 + (-(k' * cos φ)) * Y.2) * exp (-s * (Y.1 ^ 2 + Y.2 ^ 2))) := by
    intro Y
    have e1 : (k + k' * sin φ) * Y.1 + (k' * cos φ) * Y.2 = k * Y.1 + k' * (Y.1 * sin φ + Y.2 * cos φ) := by ring
    have e2 : (k - k' * sin φ) * Y.1 + (-(k' * cos φ)) * Y.2 = k * Y.1 - k' * (Y.1 * sin φ + Y.2 * cos φ) := by ring
    rw [e1, e2, cos_add, cos_sub]; ring
  have hi : ∀ p q : ℝ, Integrable fun Y : ℝ × ℝ => cos (p * Y.1 + q * Y.2) * exp (-s * (Y.1 ^ 2 + Y.2 ^ 2)) := by
    intro p q
    refine Integrable.mono' (integrable_gauss2 hs) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one _)
  simp_rw [hpt]
  rw [integral_const_mul, integral_add (hi _ _) (hi _ _), plane_gauss hs, plane_gauss hs, cosh_eq]
  have hsc : cos φ ^ 2 = 1 - sin φ ^ 2 := cos_sq' φ
  have e1 : -((k + k' * sin φ) ^ 2 + (k' * cos φ) ^ 2) / (4 * s)
      = -(k ^ 2 + k' ^ 2) / (4 * s) + -(k * k' * sin φ / (2 * s)) := by
    rw [mul_pow k' (cos φ), hsc]; field_simp; ring
  have e2 : -((k - k' * sin φ) ^ 2 + (-(k' * cos φ)) ^ 2) / (4 * s)
      = -(k ^ 2 + k' ^ 2) / (4 * s) + k * k' * sin φ / (2 * s) := by
    rw [neg_sq, mul_pow k' (cos φ), hsc]; field_simp; ring
  rw [e1, e2, exp_add, exp_add]; ring

/-! ## The integral with a Gaussian in place of `(1 + |Y|²)^(-1/2)` -/

/-- The product of the first two factors. -/
noncomputable def FG (φ : ℝ) (Y : ℝ × ℝ) : ℝ := F Y.1 * G (Y.1 * sin φ + Y.2 * cos φ)

/-- `∫ F(Y·e) G(Y·e') e^(-s|Y|²) d²Y`. -/
noncomputable def J (φ s : ℝ) : ℝ := ∫ Y : ℝ × ℝ, FG φ Y * exp (-s * (Y.1 ^ 2 + Y.2 ^ 2))

/-- Lebesgue measure on the quadrant. -/
noncomputable def quad : Measure (ℝ × ℝ) := (volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))

theorem quad_pos : ∀ᵐ p ∂quad, 0 < p.1 ∧ 0 < p.2 := by
  have h : ∀ᵐ k : ℝ ∂(volume.restrict (Ioi 0)), 0 < k := ae_restrict_mem measurableSet_Ioi
  exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

theorem quad_ne_zero : quad ≠ 0 := by
  intro h
  have h1 : quad (univ ×ˢ univ) = 0 := by rw [h]; simp
  rw [quad, Measure.prod_prod] at h1
  simp at h1

/-- An integrable function that is positive almost everywhere has a positive integral. -/
theorem integral_pos_of_ae_pos {X : Type*} [MeasurableSpace X] {μ : Measure X} (hμ : μ ≠ 0) {f : X → ℝ}
    (hfi : Integrable f μ) (hf : ∀ᵐ x ∂μ, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (hf.mono fun _ h => h.le) hfi, pos_iff_ne_zero]
  intro h0
  have h1 : ∀ᵐ x ∂μ, x ∉ Function.support f := measure_eq_zero_iff_ae_notMem.1 h0
  have h2 : ∀ᵐ x ∂μ, False := by
    filter_upwards [hf, h1] with x hx hx'
    exact hx' (ne_of_gt hx)
  exact hμ (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h2))

/-- The weight of the quadrant integral. -/
noncomputable def wJ (φ s : ℝ) (p : ℝ × ℝ) : ℝ :=
  wF p.1 * wG p.2 * (π / s * exp (-(p.1 ^ 2 + p.2 ^ 2) / (4 * s)) * cosh (p.1 * p.2 * sin φ / (2 * s)))

theorem J_eq_aux {s : ℝ} (hs : 0 < s) (φ : ℝ) : J φ s = ∫ p, wJ φ s p ∂quad ∧ Integrable (wJ φ s) quad := by
  let T : ℝ × ℝ → ℝ × ℝ → ℝ := fun Y p =>
    wF p.1 * wG p.2 * (cos (p.1 * Y.1) * cos (p.2 * (Y.1 * sin φ + Y.2 * cos φ)) * exp (-s * (Y.1 ^ 2 + Y.2 ^ 2)))
  have hA : Integrable (fun p : ℝ × ℝ => wF p.1 * wG p.2) quad := Integrable.mul_prod integrable_wF integrable_wG
  have hT : Integrable (Function.uncurry T) (volume.prod quad) := by
    refine Integrable.mono' ((integrable_gauss2 hs).mul_prod hA.norm) (Continuous.aestronglyMeasurable ?_) ?_
    · have := continuous_wF
      have := continuous_wG
      simp only [T, Function.uncurry_def]
      fun_prop
    · refine Filter.Eventually.of_forall fun z => ?_
      simp only [T, Function.uncurry_def]
      rw [norm_mul, norm_mul _ (exp _), Real.norm_of_nonneg (exp_pos _).le, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine mul_le_of_le_one_left (exp_pos _).le ?_
      rw [norm_mul]
      exact mul_le_one₀ (abs_cos_le_one _) (norm_nonneg _) (abs_cos_le_one _)
  have hin : ∀ Y : ℝ × ℝ, ∫ p, T Y p ∂quad = FG φ Y * exp (-s * (Y.1 ^ 2 + Y.2 ^ 2)) := by
    intro Y
    have : ∀ p : ℝ × ℝ, T Y p = ((wF p.1 * cos (p.1 * Y.1)) * (wG p.2 * cos (p.2 * (Y.1 * sin φ + Y.2 * cos φ))))
        * exp (-s * (Y.1 ^ 2 + Y.2 ^ 2)) := by intro p; simp only [T]; ring
    simp_rw [this]
    rw [integral_mul_const, quad, integral_prod_mul (fun k : ℝ => wF k * cos (k * Y.1))
      (fun k : ℝ => wG k * cos (k * (Y.1 * sin φ + Y.2 * cos φ))), ← F_eq, ← G_eq, FG]
  have hout : ∀ p : ℝ × ℝ, ∫ Y : ℝ × ℝ, T Y p = wJ φ s p := by
    intro p
    simp only [T]
    rw [integral_const_mul, two_cos_gauss hs, wJ]
  constructor
  · unfold J
    simp_rw [← hin, ← hout]
    haveI : SFinite quad := by unfold quad; infer_instance
    exact integral_integral_swap hT
  · haveI : SFinite quad := by unfold quad; infer_instance
    have := hT.integral_prod_right
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    exact hout p

theorem J_pos {s : ℝ} (hs : 0 < s) (φ : ℝ) : 0 < J φ s := by
  obtain ⟨h1, h2⟩ := J_eq_aux hs φ
  rw [h1]
  refine integral_pos_of_ae_pos quad_ne_zero h2 (quad_pos.mono fun p hp => ?_)
  have := wF_pos hp.1
  have := wG_pos hp.2
  have := cosh_pos (p.1 * p.2 * sin φ / (2 * s))
  unfold wJ
  positivity

theorem J_mono {s : ℝ} (hs : 0 < s) {φ ψ : ℝ} (h : |sin φ| ≤ |sin ψ|) : J φ s ≤ J ψ s := by
  obtain ⟨h1, h2⟩ := J_eq_aux hs φ
  obtain ⟨h3, h4⟩ := J_eq_aux hs ψ
  rw [h1, h3]
  refine integral_mono_ae h2 h4 (quad_pos.mono fun p hp => ?_)
  have := wF_pos hp.1
  have := wG_pos hp.2
  unfold wJ
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  rw [cosh_le_cosh, abs_div, abs_div, abs_mul (p.1 * p.2), abs_mul (p.1 * p.2)]
  gcongr

/-! ## The third factor as an integral of Gaussians -/

/-- The weight in `s`. -/
noncomputable def wS (s : ℝ) : ℝ := (√π)⁻¹ * (s ^ (1 / 2 - 1 : ℝ) * exp (-s))

theorem wS_pos {s : ℝ} (hs : 0 < s) : 0 < wS s := by
  unfold wS
  have := Real.rpow_pos_of_pos hs (1 / 2 - 1)
  have := Real.pi_pos
  positivity

theorem integrable_wS : IntegrableOn wS (Ioi 0) := by
  have h := (Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)).const_mul (√π)⁻¹
  refine h.congr (Filter.Eventually.of_forall fun k => ?_)
  simp only [wS]; ring

theorem inv_sqrt_eq {r : ℝ} (hr : 0 ≤ r) : (√(1 + r))⁻¹ = ∫ s in Ioi (0 : ℝ), wS s * exp (-s * r) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := 1 + r) (by norm_num) (by positivity)
  rw [Real.Gamma_one_half_eq] at h
  have hpt : ∀ s : ℝ, wS s * exp (-s * r) = (√π)⁻¹ * (s ^ (1 / 2 - 1 : ℝ) * exp (-((1 + r) * s))) := by
    intro s
    rw [wS, mul_assoc, mul_assoc, ← exp_add]; congr 3; ring
  simp_rw [hpt]
  rw [integral_const_mul, h, one_div, Real.inv_rpow (by positivity), ← Real.sqrt_eq_rpow]
  have : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

theorem integrable_FG {φ : ℝ} (hφ : cos φ ≠ 0) : Integrable (FG φ) := by
  have hc : Continuous (FG φ) := by
    have := continuous_F
    have := continuous_G
    unfold FG; fun_prop
  rw [Measure.volume_eq_prod, integrable_prod_iff hc.aestronglyMeasurable]
  have hG : ∀ y : ℝ, Integrable fun z : ℝ => G (y * sin φ + z * cos φ) := fun y =>
    (integrable_G.comp_add_left (y * sin φ)).comp_mul_right' hφ
  constructor
  · exact Filter.Eventually.of_forall fun y => (hG y).const_mul (F y)
  · have : ∀ y : ℝ, ∫ z : ℝ, ‖FG φ (y, z)‖ = ‖F y‖ * (|(cos φ)⁻¹| * ∫ z, G z) := by
      intro y
      simp only [FG, norm_mul]
      rw [integral_const_mul]
      congr 1
      have h1 : ∀ z : ℝ, ‖G (y * sin φ + z * cos φ)‖ = G (y * sin φ + z * cos φ) := fun z =>
        Real.norm_of_nonneg (G_pos _).le
      simp_rw [h1]
      rw [Measure.integral_comp_mul_right (fun z => G (y * sin φ + z)) (cos φ), smul_eq_mul,
        integral_add_left_eq_self G (y * sin φ)]
    simp_rw [this]
    exact integrable_F.norm.mul_const _

theorem K_eq_aux {φ : ℝ} (hφ : cos φ ≠ 0) :
    K φ = ∫ s in Ioi (0 : ℝ), wS s * J φ s ∧ IntegrableOn (fun s => wS s * J φ s) (Ioi 0) := by
  let T : ℝ × ℝ → ℝ → ℝ := fun Y s => FG φ Y * (wS s * exp (-s * (Y.1 ^ 2 + Y.2 ^ 2)))
  have hT : Integrable (Function.uncurry T) ((volume : Measure (ℝ × ℝ)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine Integrable.mono' ((integrable_FG hφ).norm.mul_prod integrable_wS.norm) ?_ ?_
    · refine (integrable_FG hφ).aestronglyMeasurable.comp_fst.mul
        (integrable_wS.aestronglyMeasurable.comp_snd.mul (Continuous.aestronglyMeasurable ?_))
      fun_prop
    · have h : ∀ᵐ k : ℝ ∂(volume.restrict (Ioi 0)), 0 < k := ae_restrict_mem measurableSet_Ioi
      refine (Measure.quasiMeasurePreserving_snd.ae h).mono fun z hz => ?_
      simp only [T, Function.uncurry_def]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) ?_) (norm_nonneg _)
      rw [exp_le_one_iff]
      have := mul_nonneg hz.le (add_nonneg (sq_nonneg z.1.1) (sq_nonneg z.1.2))
      linarith
  have hin : ∀ Y : ℝ × ℝ, ∫ s in Ioi (0 : ℝ), T Y s
      = F Y.1 * G (Y.1 * sin φ + Y.2 * cos φ) * (√(1 + (Y.1 ^ 2 + Y.2 ^ 2)))⁻¹ := by
    intro Y
    simp only [T]
    rw [integral_const_mul, ← inv_sqrt_eq (by positivity), FG]
  have hout : ∀ s : ℝ, ∫ Y : ℝ × ℝ, T Y s = wS s * J φ s := by
    intro s
    have : ∀ Y : ℝ × ℝ, T Y s = wS s * (FG φ Y * exp (-s * (Y.1 ^ 2 + Y.2 ^ 2))) := by intro Y; simp only [T]; ring
    simp_rw [this]
    rw [integral_const_mul, J]
  constructor
  · unfold K
    simp_rw [← hin, ← hout]
    exact integral_integral_swap hT
  · exact hT.integral_prod_right.congr (Filter.Eventually.of_forall fun s => hout s)

/-! ## The two statements of the paper -/

/-- **Positivity (Section 6)**: `K φ > 0` for all angles with `cos φ ≠ 0`. -/
theorem K_pos {φ : ℝ} (hφ : cos φ ≠ 0) : 0 < K φ := by
  obtain ⟨h1, h2⟩ := K_eq_aux hφ
  rw [h1]
  refine integral_pos_of_ae_pos (by simp) h2 ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
  exact mul_pos (wS_pos hs) (J_pos hs φ)

/-- `K` grows with `|sin φ|`. -/
theorem K_mono {φ ψ : ℝ} (hφ : cos φ ≠ 0) (hψ : cos ψ ≠ 0) (h : |sin φ| ≤ |sin ψ|) : K φ ≤ K ψ := by
  obtain ⟨h1, h2⟩ := K_eq_aux hφ
  obtain ⟨h3, h4⟩ := K_eq_aux hψ
  rw [h1, h3]
  refine integral_mono_ae h2 h4 ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
  exact mul_le_mul_of_nonneg_left (J_mono hs h) (wS_pos hs).le

/-- The least value is at the right angle `φ = 0`. -/
theorem K_zero_le {φ : ℝ} (hφ : cos φ ≠ 0) : K 0 ≤ K φ := K_mono (by simp) hφ (by simp)

end HRT
