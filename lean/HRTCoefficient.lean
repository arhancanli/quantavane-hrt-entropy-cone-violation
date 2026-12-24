import HRTGeodesic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Arctan

/-!
# The coefficient `c₄` from eq. (25), and its lower bound

`c4J a b c d` is the right side of eq. (25). For continuous nonnegative nonzero bumps with compact supports in the
order `B, A, C, D` it is at least `(12/π³)(132 ln 2 - 91) [bc][ad] > 0` (`c4J_lower`).
-/

open MeasureTheory Set Real

namespace HRT

/-- The four sources: `p = ((y_B, y_C), (y_A, y_D))`. -/
abbrev Four := (ℝ × ℝ) × (ℝ × ℝ)

/-- The product `b(y_B) c(y_C) a(y_A) d(y_D)`. -/
def wt (a b c d : ℝ → ℝ) (p : Four) : ℝ := b p.1.1 * c p.1.2 * (a p.2.1 * d p.2.2)

/-- `[pq] = ∬ p(y) q(y') |y - y'|⁻⁴ dy dy'`. -/
noncomputable def br (p q : ℝ → ℝ) : ℝ := ∫ y : ℝ × ℝ, p y.1 * q y.2 * (|y.1 - y.2| ^ 4)⁻¹

/-- The right side of eq. (25). -/
noncomputable def c4J (a b c d : ℝ → ℝ) : ℝ :=
  144 / π ^ 4 * ∫ p : Four, wt a b c d p * kernelJ p.2.1 p.1.1 p.1.2 p.2.2

/-- The bumps of Theorem 2: continuous, nonnegative, not zero, with compact supports in the order `B, A, C, D`. (The paper
asks for three derivatives, which are not needed for the statements below.) -/
structure Interlaced (a b c d : ℝ → ℝ) : Prop where
  ca : Continuous a
  cb : Continuous b
  cc : Continuous c
  cd : Continuous d
  ka : HasCompactSupport a
  kb : HasCompactSupport b
  kc : HasCompactSupport c
  kd : HasCompactSupport d
  na : ∀ y, 0 ≤ a y
  nb : ∀ y, 0 ≤ b y
  nc : ∀ y, 0 ≤ c y
  nd : ∀ y, 0 ≤ d y
  za : a ≠ 0
  zb : b ≠ 0
  zc : c ≠ 0
  zd : d ≠ 0
  hBA : ∀ y ∈ tsupport b, ∀ y' ∈ tsupport a, y < y'
  hAC : ∀ y ∈ tsupport a, ∀ y' ∈ tsupport c, y < y'
  hCD : ∀ y ∈ tsupport c, ∀ y' ∈ tsupport d, y < y'

variable {a b c d : ℝ → ℝ}

theorem Interlaced.wt_nonneg (h : Interlaced a b c d) (p : Four) : 0 ≤ wt a b c d p :=
  mul_nonneg (mul_nonneg (h.nb _) (h.nc _)) (mul_nonneg (h.na _) (h.nd _))

theorem Interlaced.continuous_wt (h : Interlaced a b c d) : Continuous (wt a b c d) := by
  have := h.ca
  have := h.cb
  have := h.cc
  have := h.cd
  unfold wt; fun_prop

theorem Interlaced.integrable_wt (h : Interlaced a b c d) : Integrable (wt a b c d) := by
  have ha := h.ca.integrable_of_hasCompactSupport (μ := volume) h.ka
  have hb := h.cb.integrable_of_hasCompactSupport (μ := volume) h.kb
  have hc := h.cc.integrable_of_hasCompactSupport (μ := volume) h.kc
  have hd := h.cd.integrable_of_hasCompactSupport (μ := volume) h.kd
  exact (hb.mul_prod hc).mul_prod (ha.mul_prod hd)

/-- The product of the four supports. -/
def suppSet (a b c d : ℝ → ℝ) : Set Four := (tsupport b ×ˢ tsupport c) ×ˢ (tsupport a ×ˢ tsupport d)

theorem mem_suppSet {p : Four} (hp : wt a b c d p ≠ 0) : p ∈ suppSet a b c d := by
  unfold wt at hp
  have h1 := left_ne_zero_of_mul hp
  have h2 := right_ne_zero_of_mul hp
  exact ⟨⟨subset_tsupport _ (left_ne_zero_of_mul h1), subset_tsupport _ (right_ne_zero_of_mul h1)⟩,
    ⟨subset_tsupport _ (left_ne_zero_of_mul h2), subset_tsupport _ (right_ne_zero_of_mul h2)⟩⟩

theorem Interlaced.order (h : Interlaced a b c d) {p : Four} (hp : p ∈ suppSet a b c d) :
    p.1.1 < p.2.1 ∧ p.2.1 < p.1.2 ∧ p.1.2 < p.2.2 :=
  ⟨h.hBA _ hp.1.1 _ hp.2.1, h.hAC _ hp.2.1 _ hp.1.2, h.hCD _ hp.1.2 _ hp.2.2⟩

/-- The bound of `dom_bound` as a function of the four points. -/
noncomputable def bnd (p : Four) : ℝ := ((p.1.2 - p.1.1) ^ 4 * (p.2.2 - p.2.1) ^ 4)⁻¹
  * ((∫ z, G z) ^ 2 * (2 * √((p.2.1 - p.1.1) * (p.2.2 - p.1.1) * (p.1.2 - p.2.1) * (p.2.2 - p.1.2))
    / ((p.1.2 - p.1.1) * (p.2.2 - p.2.1)))⁻¹)

theorem Interlaced.exists_bnd (h : Interlaced a b c d) : ∃ M, ∀ p ∈ suppSet a b c d, bnd p ≤ M := by
  have hK : IsCompact (suppSet a b c d) := (h.kb.prod h.kc).prod (h.ka.prod h.kd)
  have hc : ContinuousOn bnd (suppSet a b c d) := by
    have e1 : ∀ p ∈ suppSet a b c d, (p.1.2 - p.1.1) ^ 4 * (p.2.2 - p.2.1) ^ 4 ≠ 0 := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := h.order hp
      have : 0 < p.1.2 - p.1.1 := by linarith
      have : 0 < p.2.2 - p.2.1 := by linarith
      positivity
    have e2 : ∀ p ∈ suppSet a b c d, (p.1.2 - p.1.1) * (p.2.2 - p.2.1) ≠ 0 := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := h.order hp
      have : 0 < p.1.2 - p.1.1 := by linarith
      have : 0 < p.2.2 - p.2.1 := by linarith
      positivity
    have e3 : ∀ p ∈ suppSet a b c d, 2 * √((p.2.1 - p.1.1) * (p.2.2 - p.1.1) * (p.1.2 - p.2.1) * (p.2.2 - p.1.2))
        / ((p.1.2 - p.1.1) * (p.2.2 - p.2.1)) ≠ 0 := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := h.order hp
      have a1 : 0 < p.1.2 - p.1.1 := by linarith
      have a2 : 0 < p.2.2 - p.2.1 := by linarith
      have a3 : 0 < p.2.1 - p.1.1 := by linarith
      have a4 : 0 < p.2.2 - p.1.1 := by linarith
      have a5 : 0 < p.1.2 - p.2.1 := by linarith
      have a6 : 0 < p.2.2 - p.1.2 := by linarith
      have := Real.sqrt_pos.2 (by positivity : 0 < (p.2.1 - p.1.1) * (p.2.2 - p.1.1) * (p.1.2 - p.2.1) * (p.2.2 - p.1.2))
      positivity
    unfold bnd
    refine ContinuousOn.mul (ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) e1)
      (ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
        (Continuous.continuousOn (by fun_prop)) e2) e3))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨M, fun p hp => (le_abs_self _).trans (hM p hp)⟩

/-- The dominating function at the four sources. -/
noncomputable def domP (p : Four) (x : ℝ × ℝ) : ℝ := dom p.2.1 p.1.1 p.1.2 p.2.2 x

theorem domP_nonneg (p : Four) (x : ℝ × ℝ) : 0 ≤ domP p x := by unfold domP dom; positivity

theorem measurable_domP : Measurable (Function.uncurry domP) := by
  simp only [Function.uncurry_def, domP, dom, rho]; fun_prop

/-- **Domination**: the product of the bumps and of the dominating function is integrable over the four sources and the
half plane together. -/
theorem Interlaced.integrable_wt_dom (h : Interlaced a b c d) :
    Integrable (Function.uncurry fun p x => wt a b c d p * domP p x)
      ((volume : Measure Four).prod (volume.restrict halfPlane)) := by
  have hw := h.continuous_wt.measurable
  have hm : Measurable (Function.uncurry fun p x => wt a b c d p * domP p x) := by
    have h1 := measurable_domP
    simp only [Function.uncurry_def] at h1 ⊢
    exact (hw.comp measurable_fst).mul h1
  obtain ⟨M, hM⟩ := h.exists_bnd
  have hd : ∀ p, wt a b c d p ≠ 0 → IntegrableOn (domP p) halfPlane ∧ ∫ x in halfPlane, domP p x ≤ M := by
    intro p hp
    have hs := mem_suppSet hp
    obtain ⟨h1, h2, h3⟩ := h.order hs
    obtain ⟨h4, h5⟩ := dom_bound h1 h2 h3
    exact ⟨h4, h5.trans (hM p hs)⟩
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · refine Filter.Eventually.of_forall fun p => ?_
    simp only [Function.uncurry_def]
    by_cases hp : wt a b c d p = 0
    · simp [hp]
    · exact (hd p hp).1.const_mul _
  · refine (h.integrable_wt.mul_const M).mono' hm.aestronglyMeasurable.norm.integral_prod_right'
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    simp only [Function.uncurry_def]
    have e : ∀ x, ‖wt a b c d p * domP p x‖ = wt a b c d p * domP p x := fun x =>
      Real.norm_of_nonneg (mul_nonneg (h.wt_nonneg p) (domP_nonneg p x))
    simp_rw [e]
    rw [integral_const_mul]
    by_cases hp : wt a b c d p = 0
    · simp [hp]
    · exact mul_le_mul_of_nonneg_left (hd p hp).2 (h.wt_nonneg p)

/-- Every kernel that is bounded by a multiple of the dominating function may be integrated in either order. -/
theorem Interlaced.fubini (h : Interlaced a b c d) {Θ : Four → ℝ × ℝ → ℝ} (hΘ : Measurable (Function.uncurry Θ))
    {M : ℝ} (hM : ∀ p, ∀ x ∈ halfPlane, |Θ p x| ≤ M * domP p x) :
    Integrable (Function.uncurry fun p x => wt a b c d p * Θ p x) ((volume : Measure Four).prod (volume.restrict halfPlane)) ∧
      ∫ p, wt a b c d p * ∫ x in halfPlane, Θ p x = ∫ x in halfPlane, ∫ p, wt a b c d p * Θ p x := by
  have hi : Integrable (Function.uncurry fun p x => wt a b c d p * Θ p x)
      ((volume : Measure Four).prod (volume.restrict halfPlane)) := by
    refine (h.integrable_wt_dom.const_mul M).mono' ?_ ?_
    · simp only [Function.uncurry_def] at hΘ ⊢
      exact ((h.continuous_wt.measurable.comp measurable_fst).mul hΘ).aestronglyMeasurable
    · have hx : ∀ᵐ x : ℝ × ℝ ∂(volume.restrict halfPlane), x ∈ halfPlane := ae_restrict_mem measurableSet_halfPlane
      refine (Measure.quasiMeasurePreserving_snd.ae hx).mono fun z hz => ?_
      simp only [Function.uncurry_def]
      rw [norm_mul, Real.norm_of_nonneg (h.wt_nonneg _), Real.norm_eq_abs]
      calc wt a b c d z.1 * |Θ z.1 z.2| ≤ wt a b c d z.1 * (M * domP z.1 z.2) :=
            mul_le_mul_of_nonneg_left (hM _ _ hz) (h.wt_nonneg _)
        _ = M * (wt a b c d z.1 * domP z.1 z.2) := by ring
  refine ⟨hi, ?_⟩
  simp_rw [← integral_const_mul]
  exact integral_integral_swap hi

/-- The integrand of `kernelJ` at the four sources. -/
noncomputable def jInt (p : Four) (x : ℝ × ℝ) : ℝ := domP p x * cos (4 * (ang p.1.1 x - ang p.1.2 x))

theorem kernelJ_eq_jInt (p : Four) : kernelJ p.2.1 p.1.1 p.1.2 p.2.2 = ∫ x in halfPlane, jInt p x := by
  unfold kernelJ
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [jInt, domP, dom]; ring

theorem measurable_jInt : Measurable (Function.uncurry jInt) := by
  have h1 := measurable_domP
  have h2 := Real.continuous_arctan.measurable
  simp only [Function.uncurry_def, jInt, ang] at h1 ⊢
  fun_prop

theorem abs_jInt_le (p : Four) (x : ℝ × ℝ) : |jInt p x| ≤ 1 * domP p x := by
  rw [jInt, abs_mul, abs_of_nonneg (domP_nonneg p x), one_mul]
  exact mul_le_of_le_one_right (domP_nonneg p x) (abs_cos_le_one _)

theorem Interlaced.integrable_kernelJ (h : Interlaced a b c d) :
    Integrable fun p : Four => wt a b c d p * kernelJ p.2.1 p.1.1 p.1.2 p.2.2 := by
  have hi := (h.fubini measurable_jInt fun p x _ => abs_jInt_le p x).1.integral_prod_left
  refine hi.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Function.uncurry_def]
  rw [integral_const_mul, kernelJ_eq_jInt]

/-! ## The bracket -/

theorem abs_pow_four (u v : ℝ) : |u - v| ^ 4 = (v - u) ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]; ring

theorem br_pos {p q : ℝ → ℝ} (cp : Continuous p) (cq : Continuous q) (kp : HasCompactSupport p) (kq : HasCompactSupport q)
    (np : ∀ y, 0 ≤ p y) (nq : ∀ y, 0 ≤ q y) (zp : p ≠ 0) (zq : q ≠ 0)
    (hpq : ∀ y ∈ tsupport p, ∀ y' ∈ tsupport q, y < y') : 0 < br p q := by
  have hc : ContinuousOn (fun y : ℝ × ℝ => (|y.1 - y.2| ^ 4)⁻¹) (tsupport p ×ˢ tsupport q) := by
    refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun y hy => ?_
    have := hpq _ hy.1 _ hy.2
    exact pow_ne_zero _ (abs_ne_zero.2 (by linarith : y.1 - y.2 < 0).ne)
  obtain ⟨M, hM⟩ := (kp.prod kq).exists_bound_of_continuousOn hc
  have hi : Integrable fun y : ℝ × ℝ => p y.1 * q y.2 * (|y.1 - y.2| ^ 4)⁻¹ := by
    have h1 : Integrable fun y : ℝ × ℝ => p y.1 * q y.2 :=
      (cp.integrable_of_hasCompactSupport (μ := volume) kp).mul_prod (cq.integrable_of_hasCompactSupport (μ := volume) kq)
    refine (h1.mul_const M).mono' (h1.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop)))
      (Filter.Eventually.of_forall fun y => ?_)
    have hn : 0 ≤ p y.1 * q y.2 := mul_nonneg (np _) (nq _)
    rw [norm_mul, Real.norm_of_nonneg hn]
    by_cases h0 : p y.1 * q y.2 = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hM y ⟨subset_tsupport _ (left_ne_zero_of_mul h0),
        subset_tsupport _ (right_ne_zero_of_mul h0)⟩) hn
  unfold br
  rw [integral_pos_iff_support_of_nonneg (fun y => mul_nonneg (mul_nonneg (np _) (nq _)) (by positivity)) hi]
  obtain ⟨u, hu⟩ := Function.ne_iff.1 zp
  obtain ⟨v, hv⟩ := Function.ne_iff.1 zq
  have ho : IsOpen {y : ℝ × ℝ | p y.1 ≠ 0 ∧ q y.2 ≠ 0} :=
    (isOpen_ne_fun (cp.comp continuous_fst) continuous_const).inter (isOpen_ne_fun (cq.comp continuous_snd) continuous_const)
  refine (ho.measure_pos volume ⟨(u, v), hu, hv⟩).trans_le (measure_mono fun y hy => ?_)
  have hlt := hpq _ (subset_tsupport _ hy.1) _ (subset_tsupport _ hy.2)
  exact mul_ne_zero (mul_ne_zero hy.1 hy.2)
    (inv_ne_zero (pow_ne_zero _ (abs_ne_zero.2 (by linarith : y.1 - y.2 < 0).ne)))

theorem Interlaced.br_bc_pos (h : Interlaced a b c d) : 0 < br b c := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 h.za
  have hu' := subset_tsupport a hu
  exact br_pos h.cb h.cc h.kb h.kc h.nb h.nc h.zb h.zc fun y hy y' hy' => (h.hBA y hy u hu').trans (h.hAC u hu' y' hy')

theorem Interlaced.br_ad_pos (h : Interlaced a b c d) : 0 < br a d := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 h.zc
  have hu' := subset_tsupport c hu
  exact br_pos h.ca h.cd h.ka h.kd h.na h.nd h.za h.zd fun y hy y' hy' => (h.hAC y hy u hu').trans (h.hCD u hu' y' hy')

/-- **The lower bound of eq. (4) for the integral (25)**: `c₄ ≥ (12/π³)(132 ln 2 - 91) [bc][ad] > 0`. -/
theorem c4J_lower (h : Interlaced a b c d) :
    0 < 12 / π ^ 3 * (132 * log 2 - 91) * br b c * br a d ∧
      12 / π ^ 3 * (132 * log 2 - 91) * br b c * br a d ≤ c4J a b c d := by
  have hk : 0 < π * (11 * log 2 - 91 / 12) := (K_lower_bound (φ := 0) (by simp)).1
  refine ⟨mul_pos (mul_pos c4_factor.1 h.br_bc_pos) h.br_ad_pos, ?_⟩
  let g : Four → ℝ := fun p => wt a b c d p * (((p.1.2 - p.1.1) ^ 4 * (p.2.2 - p.2.1) ^ 4)⁻¹ * (π * (11 * log 2 - 91 / 12)))
  have hle : ∀ p, g p ≤ wt a b c d p * kernelJ p.2.1 p.1.1 p.1.2 p.2.2 := by
    intro p
    by_cases hp : wt a b c d p = 0
    · simp [g, hp]
    · obtain ⟨h1, h2, h3⟩ := h.order (mem_suppSet hp)
      exact mul_le_mul_of_nonneg_left (kernelJ_lower h1 h2 h3) (h.wt_nonneg p)
  have hg0 : ∀ p, 0 ≤ g p := fun p => mul_nonneg (h.wt_nonneg p) (mul_nonneg (by positivity) hk.le)
  have hgi : Integrable g := by
    refine h.integrable_kernelJ.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have := h.continuous_wt.measurable
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_of_nonneg (hg0 p)]; exact hle p
  have hg : ∫ p, g p = π * (11 * log 2 - 91 / 12) * (br b c * br a d) := by
    have e : ∀ p, g p = π * (11 * log 2 - 91 / 12)
        * ((b p.1.1 * c p.1.2 * (|p.1.1 - p.1.2| ^ 4)⁻¹) * (a p.2.1 * d p.2.2 * (|p.2.1 - p.2.2| ^ 4)⁻¹)) := by
      intro p
      simp only [g, wt, abs_pow_four, mul_inv]; ring
    simp_rw [e]
    rw [integral_const_mul, br, br]
    congr 1
    exact integral_prod_mul (fun y : ℝ × ℝ => b y.1 * c y.2 * (|y.1 - y.2| ^ 4)⁻¹)
      (fun y : ℝ × ℝ => a y.1 * d y.2 * (|y.1 - y.2| ^ 4)⁻¹)
  have hm : π * (11 * log 2 - 91 / 12) * (br b c * br a d)
      ≤ ∫ p : Four, wt a b c d p * kernelJ p.2.1 p.1.1 p.1.2 p.2.2 := by
    rw [← hg]; exact integral_mono hgi h.integrable_kernelJ hle
  have hπ := Real.pi_pos
  calc 12 / π ^ 3 * (132 * log 2 - 91) * br b c * br a d
      = 144 / π ^ 4 * (π * (11 * log 2 - 91 / 12) * (br b c * br a d)) := by rw [c4_factor.2]; ring
    _ ≤ c4J a b c d := by unfold c4J; exact mul_le_mul_of_nonneg_left hm (by positivity)

end HRT
