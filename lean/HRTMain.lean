import HRTGreen
import HRTCoefficient
import HRTMechanism
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The coefficient `c₄` of Theorem 2, from its definition (22), and its lower bound

`U p` is the extension of a bump `p` to the half plane (Section 3), and
`c4 a b c d = ½ ∫ z⁻² (∇U_B·∇U_C)(∇U_A·∇U_D) dz dy` is eq. (22). `c4_eq_c4J` is eq. (25), and `c4_lower` is the bound of
eq. (4): `c₄ ≥ (12/π³)(132 ln 2 - 91) [bc][ad] > 0` for bumps in the order `B, A, C, D`.

That `c₄` is the coefficient of `-δ⁴` in the expansion of the areas is NOT proved here.
-/

open MeasureTheory Set Real Filter
open scoped Topology

namespace HRT

/-- The kernel `𝒫(z, y) = (2/π) z³ / (z² + y²)²` of Section 3. -/
noncomputable def poisson (z y : ℝ) : ℝ := 2 / π * (z ^ 3 / (z ^ 2 + y ^ 2) ^ 2)

/-- The extension `U_p(z, y) = ∫ 𝒫(z, y - t) p(t) dt`. -/
noncomputable def U (p : ℝ → ℝ) (z y : ℝ) : ℝ := ∫ t, poisson z (y - t) * p t

/-- `∇U_p · ∇U_q` at `x = (z, y)`. -/
noncomputable def dotU (p q : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun z => U p z x.2) x.1 * deriv (fun z => U q z x.2) x.1
    + deriv (fun y => U p x.1 y) x.2 * deriv (fun y => U q x.1 y) x.2

/-- **Eq. (22)**: `c₄ = ½ ∫ w (∇U_B·∇U_C)(∇U_A·∇U_D) dz dy` over the half plane, `w = z⁻²`. -/
noncomputable def c4 (a b c d : ℝ → ℝ) : ℝ :=
  1 / 2 * ∫ x in halfPlane, (x.1 ^ 2)⁻¹ * (dotU b c x * dotU a d x)

/-! ## Derivatives of the extension -/

theorem poisson_eq (z s : ℝ) : poisson z s = 2 / π * N0 z s := by
  simp only [poisson, N0, mon, pow_zero, mul_one, div_eq_mul_inv]

theorem abs_N0_le {z : ℝ} (hz : 0 < z) (s : ℝ) : |N0 z s| ≤ z ^ 3 * (z ^ 4)⁻¹ := by
  have h : N0 z s = z ^ 3 * qq z s * 1 := congrArg Jet.f (jet_eq (s := s) hz)
  rw [h, mul_one, abs_of_nonneg (mul_nonneg (by positivity) (qq_nonneg z s))]
  exact mul_le_mul_of_nonneg_left (qq_le z s hz) (by positivity)

theorem abs_Nz_le {z : ℝ} (hz : 0 < z) (s : ℝ) : |Nz z s| ≤ 4 * (z ^ 2)⁻¹ := by
  have h : Nz z s = z ^ 2 * qq z s * (3 - 4 * (ce z s).1) := congrArg Jet.z (jet_eq (s := s) hz)
  obtain ⟨⟨h1, h2⟩, _⟩ := ce_mem (s := s) hz
  have h3 : |3 - 4 * (ce z s).1| ≤ 4 := by rw [abs_le]; constructor <;> linarith
  have h0 := qq_nonneg z s
  rw [h, abs_mul, abs_of_nonneg (by positivity)]
  calc z ^ 2 * qq z s * |3 - 4 * (ce z s).1| ≤ z ^ 2 * (z ^ 4)⁻¹ * 4 := by gcongr; exact qq_le z s hz
    _ = 4 * (z ^ 2)⁻¹ := by field_simp

theorem abs_Ny_le {z : ℝ} (hz : 0 < z) (s : ℝ) : |Ny z s| ≤ 4 * (z ^ 2)⁻¹ := by
  have h : Ny z s = z ^ 2 * qq z s * (-4 * (ce z s).2) := congrArg Jet.y (jet_eq (s := s) hz)
  obtain ⟨_, h1, h2⟩ := ce_mem (s := s) hz
  have h3 : |-4 * (ce z s).2| ≤ 4 := by rw [abs_le]; constructor <;> linarith
  have h0 := qq_nonneg z s
  rw [h, abs_mul, abs_of_nonneg (by positivity)]
  calc z ^ 2 * qq z s * |-4 * (ce z s).2| ≤ z ^ 2 * (z ^ 4)⁻¹ * 4 := by gcongr; exact qq_le z s hz
    _ = 4 * (z ^ 2)⁻¹ := by field_simp

section Extension

variable {p q : ℝ → ℝ}

theorem integrable_mul_bdd (cp : Continuous p) (kp : HasCompactSupport p) {k : ℝ → ℝ} (hk : Measurable k) {M : ℝ}
    (hM : ∀ t, |k t| ≤ M) : Integrable fun t => p t * k t := by
  refine ((cp.integrable_of_hasCompactSupport (μ := volume) kp).norm.mul_const M).mono'
    (cp.measurable.mul hk).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM t) (norm_nonneg _)

theorem measurable_N0 (z y : ℝ) : Measurable fun t => N0 z (y - t) := by simp only [N0, mon]; fun_prop
theorem measurable_Nz (z y : ℝ) : Measurable fun t => Nz z (y - t) := by simp only [Nz, mon]; fun_prop
theorem measurable_Ny (z y : ℝ) : Measurable fun t => Ny z (y - t) := by simp only [Ny, mon]; fun_prop

theorem U_eq (p : ℝ → ℝ) (z y : ℝ) : U p z y = 2 / π * ∫ t, p t * N0 z (y - t) := by
  rw [U, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => by simp only [poisson_eq]; ring)

theorem U_dz (cp : Continuous p) (kp : HasCompactSupport p) {z : ℝ} (hz : 0 < z) (y : ℝ) :
    HasDerivAt (fun z => U p z y) (2 / π * ∫ t, p t * Nz z (y - t)) z := by
  have hz2 : 0 < z / 2 := by linarith
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun z t => p t * N0 z (y - t))
    (F' := fun z t => p t * Nz z (y - t)) (x₀ := z) (s := Ioi (z / 2)) (bound := fun t => ‖p t‖ * (4 * ((z / 2) ^ 2)⁻¹))
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun z' => (cp.measurable.mul (measurable_N0 z' y)).aestronglyMeasurable)
    (integrable_mul_bdd cp kp (measurable_N0 z y) fun t => abs_N0_le hz _)
    (cp.measurable.mul (measurable_Nz z y)).aestronglyMeasurable
    (Eventually.of_forall fun t z' hz' => ?_)
    ((cp.integrable_of_hasCompactSupport (μ := volume) kp).norm.mul_const _)
    (Eventually.of_forall fun t z' hz' => ?_)).2
  · have h2 := h.const_mul (2 / π)
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun z' => U_eq p z' y)
  · have h1 : z / 2 < z' := hz'
    have h0 : 0 < z' := hz2.trans h1
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((abs_Nz_le h0 _).trans ?_) (norm_nonneg _)
    gcongr
  · have h1 : z / 2 < z' := hz'
    have h0 : 0 < z' := hz2.trans h1
    exact (N0_dz (by positivity)).const_mul (p t)

theorem U_dy (cp : Continuous p) (kp : HasCompactSupport p) {z : ℝ} (hz : 0 < z) (y : ℝ) :
    HasDerivAt (fun y => U p z y) (2 / π * ∫ t, p t * Ny z (y - t)) y := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun y t => p t * N0 z (y - t))
    (F' := fun y t => p t * Ny z (y - t)) (x₀ := y) (s := univ) (bound := fun t => ‖p t‖ * (4 * (z ^ 2)⁻¹))
    Filter.univ_mem
    (Eventually.of_forall fun y' => (cp.measurable.mul (measurable_N0 z y')).aestronglyMeasurable)
    (integrable_mul_bdd cp kp (measurable_N0 z y) fun t => abs_N0_le hz _)
    (cp.measurable.mul (measurable_Ny z y)).aestronglyMeasurable
    (Eventually.of_forall fun t y' _ => ?_)
    ((cp.integrable_of_hasCompactSupport (μ := volume) kp).norm.mul_const _)
    (Eventually.of_forall fun t y' _ => ?_)).2
  · have h2 := h.const_mul (2 / π)
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y' => U_eq p z y')
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (abs_Ny_le hz _) (norm_nonneg _)
  · exact ((N0_ds (by positivity)).comp_sub_const y' t).const_mul (p t)

/-- The product of two gradients as an integral over the two sources. -/
theorem dotU_eq (cp : Continuous p) (kp : HasCompactSupport p) (cq : Continuous q) (kq : HasCompactSupport q)
    {x : ℝ × ℝ} (hx : 0 < x.1) :
    dotU p q x = (2 / π) ^ 2 * ∫ y : ℝ × ℝ, p y.1 * q y.2 * gg (jet x.1 (x.2 - y.1)) (jet x.1 (x.2 - y.2)) := by
  have a1 := integrable_mul_bdd cp kp (measurable_Nz x.1 x.2) fun t => abs_Nz_le hx _
  have a2 := integrable_mul_bdd cq kq (measurable_Nz x.1 x.2) fun t => abs_Nz_le hx _
  have a3 := integrable_mul_bdd cp kp (measurable_Ny x.1 x.2) fun t => abs_Ny_le hx _
  have a4 := integrable_mul_bdd cq kq (measurable_Ny x.1 x.2) fun t => abs_Ny_le hx _
  have e : ∫ y : ℝ × ℝ, p y.1 * q y.2 * gg (jet x.1 (x.2 - y.1)) (jet x.1 (x.2 - y.2))
      = (∫ t, p t * Nz x.1 (x.2 - t)) * (∫ t, q t * Nz x.1 (x.2 - t))
        + (∫ t, p t * Ny x.1 (x.2 - t)) * ∫ t, q t * Ny x.1 (x.2 - t) := by
    rw [← integral_prod_mul, ← integral_prod_mul, ← integral_add (a1.mul_prod a2) (a3.mul_prod a4), Measure.volume_eq_prod]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [gg, jet]; ring
  rw [dotU, (U_dz cp kp hx x.2).deriv, (U_dz cq kq hx x.2).deriv, (U_dy cp kp hx x.2).deriv, (U_dy cq kq hx x.2).deriv, e]
  ring

end Extension

/-! ## Eq. (22) equals eq. (25) -/

/-- The gradient integrand at the four sources. -/
noncomputable def g18 (p : Four) (x : ℝ × ℝ) : ℝ := onH I1 p.2.1 p.1.1 p.1.2 p.2.2 x

theorem measurable_g18 : Measurable (Function.uncurry g18) := by
  simp only [Function.uncurry_def, g18, onH, I1, gg, jet, Nz, Ny, mon]
  fun_prop

variable {a b c d : ℝ → ℝ}

/-- **Eq. (25)**: the coefficient (22) is the fourfold integral over the sources. -/
theorem c4_eq_c4J (h : Interlaced a b c d) : c4 a b c d = c4J a b c d := by
  obtain ⟨M, _, hM⟩ := bound_I1
  have hb : ∀ p, ∀ x ∈ halfPlane, |g18 p x| ≤ M * domP p x := by
    intro p x hx
    have hx0 : 0 < x.1 := hx
    rw [domP, dom_eq _ _ _ _ hx0]
    exact hM x.1 _ _ _ _ hx0
  have e1 : ∀ x ∈ halfPlane, (x.1 ^ 2)⁻¹ * (dotU b c x * dotU a d x)
      = (2 / π) ^ 4 * ∫ p, wt a b c d p * g18 p x := by
    intro x hx
    have hx0 : 0 < x.1 := hx
    have e2 : ∀ p : Four, wt a b c d p * g18 p x = (x.1 ^ 2)⁻¹
        * ((b p.1.1 * c p.1.2 * gg (jet x.1 (x.2 - p.1.1)) (jet x.1 (x.2 - p.1.2)))
          * (a p.2.1 * d p.2.2 * gg (jet x.1 (x.2 - p.2.1)) (jet x.1 (x.2 - p.2.2)))) := by
      intro p; simp only [wt, g18, onH, I1]; ring
    simp_rw [e2]
    rw [integral_const_mul, Measure.volume_eq_prod (α := ℝ × ℝ) (β := ℝ × ℝ),
      integral_prod_mul (fun y : ℝ × ℝ => b y.1 * c y.2 * gg (jet x.1 (x.2 - y.1)) (jet x.1 (x.2 - y.2)))
        (fun y : ℝ × ℝ => a y.1 * d y.2 * gg (jet x.1 (x.2 - y.1)) (jet x.1 (x.2 - y.2))),
      dotU_eq h.cb h.kb h.cc h.kc hx0, dotU_eq h.ca h.ka h.cd h.kd hx0]
    ring
  have e3 : ∀ p : Four, wt a b c d p * ∫ x in halfPlane, g18 p x
      = 18 * (wt a b c d p * kernelJ p.2.1 p.1.1 p.1.2 p.2.2) := by
    intro p
    by_cases hp : wt a b c d p = 0
    · simp [hp]
    · obtain ⟨h1, h2, h3⟩ := h.order (mem_suppSet hp)
      have h4 : ∫ x in halfPlane, g18 p x = 18 * kernelJ p.2.1 p.1.1 p.1.2 p.2.2 := by
        have h5 := green_point (dom_bound h1 h2 h3).1
        simp only [g18]
        rw [h5, setIntegral_congr_fun measurableSet_halfPlane fun x hx => I2_eq _ _ _ _ hx, integral_const_mul,
          kernelJ_eq_jInt]
        rfl
      rw [h4]; ring
  rw [c4, c4J, setIntegral_congr_fun measurableSet_halfPlane e1, integral_const_mul, ← (h.fubini measurable_g18 hb).2]
  simp_rw [e3]
  rw [integral_const_mul]
  have := Real.pi_pos
  field_simp
  ring

/-- **The lower bound of eq. (4)**: `c₄ ≥ (12/π³)(132 ln 2 - 91) [bc][ad] > 0`, with `c₄` defined by eq. (22). -/
theorem c4_lower (h : Interlaced a b c d) :
    0 < 12 / π ^ 3 * (132 * log 2 - 91) * br b c * br a d ∧
      12 / π ^ 3 * (132 * log 2 - 91) * br b c * br a d ≤ c4 a b c d := by
  rw [c4_eq_c4J h]; exact c4J_lower h

/-- The same with the hypotheses of Theorem 2 written out: nonzero nonnegative `C³` functions on the line with compact
supports in the order `B, A, C, D`. -/
theorem c4_lower_of_contDiff (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b) (hc : ContDiff ℝ 3 c) (hd : ContDiff ℝ 3 d)
    (ka : HasCompactSupport a) (kb : HasCompactSupport b) (kc : HasCompactSupport c) (kd : HasCompactSupport d)
    (na : ∀ y, 0 ≤ a y) (nb : ∀ y, 0 ≤ b y) (nc : ∀ y, 0 ≤ c y) (nd : ∀ y, 0 ≤ d y)
    (za : a ≠ 0) (zb : b ≠ 0) (zc : c ≠ 0) (zd : d ≠ 0)
    (hBA : ∀ y ∈ tsupport b, ∀ y' ∈ tsupport a, y < y') (hAC : ∀ y ∈ tsupport a, ∀ y' ∈ tsupport c, y < y')
    (hCD : ∀ y ∈ tsupport c, ∀ y' ∈ tsupport d, y < y') :
    0 < 12 / π ^ 3 * (132 * log 2 - 91) * br b c * br a d ∧
      12 / π ^ 3 * (132 * log 2 - 91) * br b c * br a d ≤ c4 a b c d :=
  c4_lower ⟨ha.continuous, hb.continuous, hc.continuous, hd.continuous, ka, kb, kc, kd, na, nb, nc, nd, za, zb, zc, zd,
    hBA, hAC, hCD⟩

/-- The sentence after Theorem 2: IF a function `Q` has the expansion (3) with this `c₄` and `c₂ = (6/π)([bc] + [ad])`,
then `Q(δ, η) < 0` for small `δ` and `0 < η < (c₄/c₂) δ²/2`. The expansion is a hypothesis. -/
theorem violation_of_expansion_c4 (h : Interlaced a b c d) {Q : ℝ → ℝ → ℝ} {C δ₁ : ℝ} (hC : 0 ≤ C) (hδ₁ : 0 < δ₁)
    (hQ : ∀ δ η, 0 < δ → δ ≤ δ₁ → 0 < η → η ≤ 1 →
      |Q δ η + c4 a b c d * δ ^ 4 - 6 / π * (br b c + br a d) * η * δ ^ 2| ≤ C * (δ ^ 6 + η * δ ^ 4)) :
    ∃ δ₀ > 0, ∀ δ η, 0 < δ → δ ≤ δ₀ → 0 < η →
      η < 1 / 2 * (c4 a b c d / (6 / π * (br b c + br a d))) * δ ^ 2 → Q δ η < 0 :=
  violation_of_expansion ((c4_lower h).1.trans_le (c4_lower h).2)
    (mul_pos (div_pos (by norm_num) Real.pi_pos) (add_pos h.br_bc_pos h.br_ad_pos)) hC hδ₁ hQ

end HRT
