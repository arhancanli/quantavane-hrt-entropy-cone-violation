import HRTFourier
import HRTConstant

/-!
# The value `K(0) = π (11 ln 2 - 91/12)` of Section 6, and the lower bound for `K`

Route: `K 0` is an integral over `s > 0` and the quadrant `k, k' > 0`. The integral over `s` is
`2π e^(-ρ)/ρ`, `ρ = |(k, k')|` (primitive with the error function). With `k' = k t` the integral over `k` is a Gamma
integral, and the last integral over `t` has an elementary primitive in `v = 1 + t/(1 + √(1 + t²))`.
-/

open MeasureTheory Set Real Filter
open scoped Topology

namespace HRT

/-! ## The integral over `s` -/

/-- `∫₀ˣ e^(-t²) dt`. -/
noncomputable def er (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, exp (-1 * t ^ 2)

theorem er_deriv (x : ℝ) : HasDerivAt er (exp (-1 * x ^ 2)) x := by
  have hc : Continuous fun t : ℝ => exp (-1 * t ^ 2) := by fun_prop
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem er_neg (x : ℝ) : er (-x) = -er x := by
  unfold er
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) (fun t : ℝ => exp (-1 * t ^ 2))
  simp only [neg_sq, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

theorem er_atTop : Tendsto er atTop (𝓝 (√π / 2)) := by
  have h := intervalIntegral_tendsto_integral_Ioi (f := fun t : ℝ => exp (-1 * t ^ 2)) (μ := volume) 0
    (integrable_exp_neg_mul_sq one_pos).integrableOn (tendsto_id (α := ℝ) (x := atTop))
  rw [integral_gaussian_Ioi, div_one] at h
  exact h

theorem er_atBot : Tendsto er atBot (𝓝 (-(√π / 2))) := by
  have h := (er_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, er_neg, neg_neg]

/-- The integral over `s`: `∫ wS(s) (π/s) e^(-ρ²/4s) ds = 2π e^(-ρ)/ρ`. -/
theorem bessel_half {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun s => wS s * (π / s * exp (-ρ ^ 2 / (4 * s)))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), wS s * (π / s * exp (-ρ ^ 2 / (4 * s))) = 2 * π * exp (-ρ) / ρ := by
  let g : ℝ → ℝ := fun s => exp (-ρ) * er (√s - ρ / 2 * (√s)⁻¹) - exp ρ * er (√s + ρ / 2 * (√s)⁻¹)
  let g' : ℝ → ℝ := fun s => ρ / (2 * √π) * (wS s * (π / s * exp (-ρ ^ 2 / (4 * s))))
  let L : ℝ := exp (-ρ) * (-(√π / 2)) - exp ρ * (√π / 2)
  have hsp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hρ2 : 0 < ρ / 2 := by positivity
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (g' s) s := by
    intro s hs
    have hs' : (0 : ℝ) < s := hs
    have hv : 0 < √s := Real.sqrt_pos.2 hs'
    have hvs : √s ^ 2 = s := Real.sq_sqrt hs'.le
    have h1 := Real.hasDerivAt_sqrt hs'.ne'
    have h2 := (h1.inv hv.ne').const_mul (ρ / 2)
    have hp := (er_deriv (√s - ρ / 2 * (√s)⁻¹)).comp s (h1.sub h2)
    have hq := (er_deriv (√s + ρ / 2 * (√s)⁻¹)).comp s (h1.add h2)
    have h := (hp.const_mul (exp (-ρ))).sub (hq.const_mul (exp ρ))
    refine HasDerivAt.congr_deriv (f := g) h (Eq.symm ?_)
    have hE : ∀ x : ℝ, exp (-ρ) * exp x = exp (-ρ + x) := fun x => (exp_add _ _).symm
    have hE' : ∀ x : ℝ, exp ρ * exp x = exp (ρ + x) := fun x => (exp_add _ _).symm
    have e1 : -ρ + -1 * (√s - ρ / 2 * (√s)⁻¹) ^ 2 = -s + -ρ ^ 2 / (4 * s) := by
      have : (√s - ρ / 2 * (√s)⁻¹) ^ 2 = √s ^ 2 - ρ + ρ ^ 2 / (4 * √s ^ 2) := by field_simp; ring
      rw [this, hvs]; ring
    have e2 : ρ + -1 * (√s + ρ / 2 * (√s)⁻¹) ^ 2 = -s + -ρ ^ 2 / (4 * s) := by
      have : (√s + ρ / 2 * (√s)⁻¹) ^ 2 = √s ^ 2 + ρ + ρ ^ 2 / (4 * √s ^ 2) := by field_simp; ring
      rw [this, hvs]; ring
    have e3 : s ^ (1 / 2 - 1 : ℝ) = (√s)⁻¹ := by
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hs'.le, Real.sqrt_eq_rpow]
    rw [← mul_assoc, ← mul_assoc, hE, hE', e1, e2, exp_add]
    simp only [g', wS, e3]
    have hπ : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    have h4 : π / s = √π ^ 2 / √s ^ 2 := by rw [hπ, hvs]
    rw [h4]
    field_simp
    ring
  have hpos : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ g' s := by
    intro s hs
    have hs' : (0 : ℝ) < s := hs
    have := wS_pos hs'
    have := Real.pi_pos
    simp only [g']
    positivity
  have hsqrt0 : Tendsto (fun s : ℝ => √s) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have hinv0 : Tendsto (fun s : ℝ => ρ / 2 * (√s)⁻¹) (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atTop hρ2 (tendsto_inv_nhdsGT_zero.comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨hsqrt0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using Real.sqrt_pos.2 hs
  have hinvT : Tendsto (fun s : ℝ => ρ / 2 * (√s)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (ρ / 2)
    simpa using this
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 L) := by
    refine ((er_atBot.comp ?_).const_mul _).sub ((er_atTop.comp ?_).const_mul _)
    · simpa [sub_eq_add_neg] using hsqrt0.add_atBot (tendsto_neg_atTop_atBot.comp hinv0)
    · exact hsqrt0.add_atTop hinv0
  have hgT : Tendsto g atTop (𝓝 (exp (-ρ) * (√π / 2) - exp ρ * (√π / 2))) := by
    refine ((er_atTop.comp ?_).const_mul _).sub ((er_atTop.comp ?_).const_mul _)
    · simpa [sub_eq_add_neg] using Real.tendsto_sqrt_atTop.atTop_add hinvT.neg
    · exact Real.tendsto_sqrt_atTop.atTop_add hinvT
  let f : ℝ → ℝ := Function.update g 0 L
  have hfd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt f (g' s) s := by
    intro s hs
    refine (hd s hs).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < s from hs)] with x hx
    exact Function.update_of_ne (ne_of_gt hx) _ _
  have hfc : ContinuousWithinAt f (Ici 0) 0 := by
    refine continuousWithinAt_update_same.2 ?_
    rwa [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, eq_comm]]
  have hfT : Tendsto f atTop (𝓝 (exp (-ρ) * (√π / 2) - exp ρ * (√π / 2))) := by
    refine hgT.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (Function.update_of_ne (ne_of_gt hx) _ _).symm
  have hi := integrableOn_Ioi_deriv_of_nonneg hfc hfd hpos hfT
  have hv := integral_Ioi_of_hasDerivAt_of_nonneg hfc hfd hpos hfT
  have hf0 : f 0 = L := Function.update_self _ _ _
  have hc : ρ / (2 * √π) ≠ 0 := by positivity
  constructor
  · have := hi.const_mul (ρ / (2 * √π))⁻¹
    refine this.congr (Eventually.of_forall fun s => ?_)
    simp only [g']
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · simp only [g'] at hv
    rw [integral_const_mul, hf0] at hv
    have h5 : exp (-ρ) * (√π / 2) - exp ρ * (√π / 2) - L = √π * exp (-ρ) := by simp only [L]; ring
    rw [h5] at hv
    have hπ : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
    have h6 : ∀ x : ℝ, ρ / (2 * √π) * x = √π * exp (-ρ) → x = 2 * π * exp (-ρ) / ρ := by
      intro x hx
      rw [← hπ]
      field_simp at hx ⊢
      linear_combination hx
    exact h6 _ hv

/-! ## The integral over the quadrant -/

/-- The integrand on the quadrant after the integral over `s`. -/
noncomputable def hQ (p : ℝ × ℝ) : ℝ := wF p.1 * wG p.2 * (2 * π * exp (-√(p.1 ^ 2 + p.2 ^ 2)) / √(p.1 ^ 2 + p.2 ^ 2))

theorem measurable_hQ : Measurable hQ := by
  have := continuous_wF.measurable
  have := continuous_wG.measurable
  unfold hQ; fun_prop

theorem integrable_hQ : Integrable hQ quad := by
  have h1 : IntegrableOn (fun k : ℝ => 2 * π / 6 * (k ^ 2 * exp (-k))) (Ioi 0) := (integrable_pow_exp 2).const_mul _
  refine Integrable.mono' (Integrable.mul_prod h1 integrable_wG) measurable_hQ.aestronglyMeasurable
    (quad_pos.mono fun p hp => ?_)
  obtain ⟨h2, h3⟩ := hp
  have hw := wG_pos h3
  have hf := wF_pos h2
  have hπ := Real.pi_pos
  have hr : p.1 ≤ √(p.1 ^ 2 + p.2 ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg p.2])
  have hr0 : 0 < √(p.1 ^ 2 + p.2 ^ 2) := lt_of_lt_of_le h2 hr
  have hn : 0 ≤ hQ p := by unfold hQ; positivity
  rw [Real.norm_of_nonneg hn, hQ]
  have h4 : 2 * π * exp (-√(p.1 ^ 2 + p.2 ^ 2)) / √(p.1 ^ 2 + p.2 ^ 2) ≤ 2 * π * 1 / p.1 := by
    gcongr
    exact exp_le_one_iff.2 (by linarith)
  calc wF p.1 * wG p.2 * (2 * π * exp (-√(p.1 ^ 2 + p.2 ^ 2)) / √(p.1 ^ 2 + p.2 ^ 2))
      ≤ wF p.1 * wG p.2 * (2 * π * 1 / p.1) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by unfold wF; field_simp

theorem K_zero_quad : K 0 = ∫ p, hQ p ∂quad := by
  haveI : SFinite quad := by unfold quad; infer_instance
  let T : ℝ → ℝ × ℝ → ℝ := fun s p => wS s * wJ 0 s p
  have hTe : ∀ s p, T s p = wF p.1 * wG p.2 * (wS s * (π / s * exp (-√(p.1 ^ 2 + p.2 ^ 2) ^ 2 / (4 * s)))) := by
    intro s p
    simp only [T, wJ, sin_zero, mul_zero, zero_div, cosh_zero, mul_one]
    rw [Real.sq_sqrt (by positivity)]; ring
  have hr0 : ∀ p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 → 0 < √(p.1 ^ 2 + p.2 ^ 2) := fun p hp =>
    Real.sqrt_pos.2 (by have := hp.1; positivity)
  have hin : ∀ p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 → ∫ s in Ioi (0 : ℝ), T s p = hQ p := by
    intro p hp
    simp_rw [hTe]
    rw [integral_const_mul, (bessel_half (hr0 p hp)).2, hQ]
  have hT : Integrable (Function.uncurry T) ((volume.restrict (Ioi (0 : ℝ))).prod quad) := by
    have hm : Measurable (Function.uncurry T) := by
      have := continuous_wF.measurable
      have := continuous_wG.measurable
      have h1 : Measurable wS := by unfold wS; fun_prop
      simp only [Function.uncurry_def, hTe]
      fun_prop
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    constructor
    · refine quad_pos.mono fun p hp => ?_
      simp only [Function.uncurry_def, hTe]
      exact (bessel_half (hr0 p hp)).1.const_mul _
    · refine integrable_hQ.congr (quad_pos.mono fun p hp => ?_)
      simp only [Function.uncurry_def]
      rw [← hin p hp]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs' : (0 : ℝ) < s := hs
      have := wS_pos hs'
      have := wF_pos hp.1
      have := wG_pos hp.2
      have := Real.pi_pos
      refine (Real.norm_of_nonneg ?_).symm
      rw [hTe]; positivity
  calc K 0 = ∫ s in Ioi (0 : ℝ), wS s * J 0 s := (K_eq_aux (φ := 0) (by simp)).1
    _ = ∫ s in Ioi (0 : ℝ), ∫ p, T s p ∂quad := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        simp only [T]
        rw [integral_const_mul, (J_eq_aux hs 0).1]
    _ = ∫ p, (∫ s in Ioi (0 : ℝ), T s p) ∂quad := integral_integral_swap hT
    _ = ∫ p, hQ p ∂quad := integral_congr_ae (quad_pos.mono hin)

/-! ## The substitution `k' = k t` and the integral over `k` -/

theorem gamma_int (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun k : ℝ => k ^ n * exp (-(a * k))) (Ioi 0) ∧
      ∫ k in Ioi (0 : ℝ), k ^ n * exp (-(a * k)) = n.factorial / a ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) ha
  rw [Real.Gamma_nat_eq_factorial] at h
  have h2 : ∫ k in Ioi (0 : ℝ), k ^ n * exp (-(a * k)) = n.factorial / a ^ (n + 1) := by
    calc _ = _ := by simpa only [add_sub_cancel_right, Real.rpow_natCast] using h
      _ = _ := by
        rw [show (1 / a) ^ ((n : ℝ) + 1) = (1 / a) ^ (n + 1) by exact_mod_cast Real.rpow_natCast (1 / a) (n + 1)]
        rw [one_div, inv_pow]; ring
  refine ⟨?_, h2⟩
  by_contra hni
  rw [integral_undef hni] at h2
  have : (0 : ℝ) < n.factorial / a ^ (n + 1) := by positivity
  linarith

/-- `√(1 + t²)`. -/
noncomputable def rt (t : ℝ) : ℝ := √(1 + t ^ 2)

theorem rt_pos (t : ℝ) : 0 < rt t := Real.sqrt_pos.2 (by positivity)
theorem rt_sq (t : ℝ) : rt t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
theorem continuous_rt : Continuous rt := by unfold rt; fun_prop

/-- The integrand in the coordinates `k, t`. -/
noncomputable def V (k t : ℝ) : ℝ := 2 * π / rt t / 12 * (k ^ 3 * exp (-((1 + t + rt t) * k))
  + t * (k ^ 4 * exp (-((1 + t + rt t) * k))))

/-- The integrand of the last integral. -/
noncomputable def lastInt (t : ℝ) : ℝ := π * ((1 + t + rt t) + 4 * t) / ((1 + t + rt t) ^ 5 * rt t)

theorem V_eq {k t : ℝ} (hk : 0 < k) : k * hQ (k, k * t) = V k t := by
  have h1 : √(k ^ 2 + (k * t) ^ 2) = k * rt t := by
    rw [rt, show k ^ 2 + (k * t) ^ 2 = k ^ 2 * (1 + t ^ 2) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hk.le]
  have h2 : exp (-((1 + t + rt t) * k)) = exp (-k) * exp (-(k * t)) * exp (-(k * rt t)) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have := rt_pos t
  simp only [hQ, V, wF, wG, h1, h2]
  field_simp
  ring

theorem V_int {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun k => V k t) (Ioi 0) ∧ ∫ k in Ioi (0 : ℝ), V k t = lastInt t := by
  have hr := rt_pos t
  have ha : 0 < 1 + t + rt t := by positivity
  obtain ⟨h1, h2⟩ := gamma_int 3 ha
  obtain ⟨h3, h4⟩ := gamma_int 4 ha
  constructor
  · exact (h1.add (h3.const_mul t)).const_mul _
  · unfold V
    rw [integral_const_mul, integral_add h1 (h3.const_mul t), integral_const_mul, h2, h4, lastInt]
    simp only [Nat.factorial]
    push_cast
    field_simp
    ring

/-! ## The last integral -/

/-- The primitive of the last integral. -/
noncomputable def Phi (v : ℝ) : ℝ := 1 / 8 * (32 * v⁻¹ + 88 * log v - 84 * v + 17 * v ^ 2 - 5 / 3 * v ^ 3)

/-- The variable `v = 1 + t/(1 + √(1+t²))`. -/
noncomputable def vv (t : ℝ) : ℝ := 1 + t / (1 + rt t)

theorem Phi_deriv {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => π * Phi (vv t)) (lastInt t) t := by
  have hr := rt_pos t
  have hr2 := rt_sq t
  have h1 : HasDerivAt rt (t / rt t) t := by
    have h := ((hasDerivAt_pow 2 t).const_add 1).sqrt (by positivity)
    refine HasDerivAt.congr_deriv (f := rt) h ?_
    show ((2 : ℕ) : ℝ) * t ^ 1 / (2 * rt t) = t / rt t
    push_cast
    rw [pow_one, mul_div_mul_left _ _ two_ne_zero]
  have h2 : HasDerivAt vv (1 / (rt t * (1 + rt t))) t := by
    have h := ((hasDerivAt_id t).div (h1.const_add 1) (by positivity)).const_add 1
    refine HasDerivAt.congr_deriv (f := vv) h ?_
    show (1 * (1 + rt t) - t * (t / rt t)) / (1 + rt t) ^ 2 = 1 / (rt t * (1 + rt t))
    field_simp
    first
    | linear_combination hr2
    | linear_combination -hr2
    | linear_combination (1 + rt t) * hr2
  have hv : 0 < vv t := by unfold vv; positivity
  have h3 : HasDerivAt Phi (1 / 8 * (-32 / vv t ^ 2 + 88 / vv t - 84 + 34 * vv t - 5 * vv t ^ 2)) (vv t) := by
    have h := (((((hasDerivAt_inv hv.ne').const_mul 32).add ((Real.hasDerivAt_log hv.ne').const_mul 88)).sub
      ((hasDerivAt_id (vv t)).const_mul 84)).add ((hasDerivAt_pow 2 (vv t)).const_mul 17)).sub
      ((hasDerivAt_pow 3 (vv t)).const_mul (5 / 3)) |>.const_mul (1 / 8)
    refine HasDerivAt.congr_deriv (f := Phi) h ?_
    show 1 / 8 * (32 * -(vv t ^ 2)⁻¹ + 88 * (vv t)⁻¹ - 84 * 1 + 17 * (((2 : ℕ) : ℝ) * vv t ^ 1)
      - 5 / 3 * (((3 : ℕ) : ℝ) * vv t ^ 2)) = _
    push_cast
    field_simp
    ring
  have h := (h3.comp t h2).const_mul π
  refine HasDerivAt.congr_deriv (f := fun t => π * Phi (vv t)) h ?_
  have ha : 0 < 1 + t + rt t := by positivity
  have hb : 0 < 1 + rt t := by positivity
  have e1 : 2 - vv t = 2 / (1 + t + rt t) := by
    unfold vv; field_simp; linear_combination hr2
  have e2 : 5 * vv t - 4 = (1 + t + rt t + 4 * t) / (1 + rt t) := by unfold vv; field_simp; ring
  have e3 : vv t = (1 + t + rt t) / (1 + rt t) := by unfold vv; field_simp; ring
  have e4 : 1 / 8 * (-32 / vv t ^ 2 + 88 / vv t - 84 + 34 * vv t - 5 * vv t ^ 2)
      = 1 / 8 * ((2 - vv t) ^ 3 * (5 * vv t - 4) / vv t ^ 2) := by field_simp; ring
  rw [e4, e1, e2, e3, lastInt]
  field_simp
  ring

theorem vv_tendsto : Tendsto vv atTop (𝓝 2) := by
  have h : Tendsto (fun t : ℝ => 2 - vv t) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t : ℝ => 2 * t⁻¹) ?_ ?_ (by simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ))
    all_goals
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hr := rt_pos t
      have hr2 := rt_sq t
      have e1 : 2 - vv t = 2 / (1 + t + rt t) := by unfold vv; field_simp; linear_combination hr2
      rw [e1]
    · positivity
    · rw [div_eq_mul_inv]
      gcongr
      linarith
  have := h.const_sub 2
  simpa using this

theorem last_integral :
    IntegrableOn lastInt (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), lastInt t = π * (11 * log 2 - 91 / 12) := by
  have hc : ContinuousAt Phi 2 := by
    unfold Phi
    have h1 : ContinuousAt (fun v : ℝ => v⁻¹) 2 := continuousAt_inv₀ two_ne_zero
    have h2 : ContinuousAt log 2 := Real.continuousAt_log two_ne_zero
    fun_prop
  have ht := ((hc.tendsto.comp vv_tendsto).const_mul π)
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => π * Phi (vv t)) (lastInt t) t := fun t ht => Phi_deriv ht
  have hp : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ lastInt t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have := rt_pos t
    have := Real.pi_pos
    unfold lastInt; positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht]
  simp only [vv, Phi, zero_div, add_zero, log_one]
  ring

/-! ## The value -/

/-- **The value of Section 6**: `K(0) = π (11 ln 2 - 91/12)`. -/
theorem K_zero : K 0 = π * (11 * log 2 - 91 / 12) := by
  have hVi : Integrable (Function.uncurry V) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hm : Measurable (Function.uncurry V) := by
      have := continuous_rt.measurable
      simp only [Function.uncurry_def, V]
      fun_prop
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    constructor
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (V_int ht).1
    · refine last_integral.1.congr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      have ht' : (0 : ℝ) < t := ht
      show lastInt t = ∫ k in Ioi (0 : ℝ), ‖V k t‖
      rw [← (V_int ht').2]
      refine setIntegral_congr_fun measurableSet_Ioi fun k hk => ?_
      have hk' : (0 : ℝ) < k := hk
      have := rt_pos t
      have := Real.pi_pos
      refine (Real.norm_of_nonneg ?_).symm
      unfold V; positivity
  have hQi := integrable_hQ
  rw [quad] at hQi
  calc K 0 = ∫ p, hQ p ∂quad := K_zero_quad
    _ = ∫ k in Ioi (0 : ℝ), ∫ k' in Ioi (0 : ℝ), hQ (k, k') := by rw [quad]; exact integral_prod _ hQi
    _ = ∫ k in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), V k t := by
        refine setIntegral_congr_fun measurableSet_Ioi fun k hk => ?_
        have hk' : (0 : ℝ) < k := hk
        have h := integral_comp_mul_left_Ioi (fun x => hQ (k, x)) 0 hk'
        rw [mul_zero, smul_eq_mul] at h
        have h2 : ∫ t in Ioi (0 : ℝ), V k t = k * ∫ t in Ioi (0 : ℝ), hQ (k, k * t) := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun t _ => (V_eq hk').symm
        show ∫ k' in Ioi (0 : ℝ), hQ (k, k') = ∫ t in Ioi (0 : ℝ), V k t
        rw [h2, h, ← mul_assoc, mul_inv_cancel₀ hk'.ne', one_mul]
    _ = ∫ t in Ioi (0 : ℝ), ∫ k in Ioi (0 : ℝ), V k t := integral_integral_swap hVi
    _ = ∫ t in Ioi (0 : ℝ), lastInt t := setIntegral_congr_fun measurableSet_Ioi fun t ht => (V_int ht).2
    _ = π * (11 * log 2 - 91 / 12) := last_integral.2

/-- **The lower bound of Section 6**: for every crossing angle `K φ ≥ π (11 ln 2 - 91/12) > 0`. -/
theorem K_lower_bound {φ : ℝ} (hφ : cos φ ≠ 0) :
    0 < π * (11 * log 2 - 91 / 12) ∧ π * (11 * log 2 - 91 / 12) ≤ K φ :=
  ⟨lt_trans (by norm_num) K0_value_bounds.1, K_zero ▸ K_zero_le hφ⟩

/-- The constant of eq. (4): `144/π⁴ K φ ≥ 12/π³ (132 ln 2 - 91) > 0`. -/
theorem c4_kernel_bound {φ : ℝ} (hφ : cos φ ≠ 0) :
    0 < 12 / π ^ 3 * (132 * log 2 - 91) ∧ 12 / π ^ 3 * (132 * log 2 - 91) ≤ 144 / π ^ 4 * K φ := by
  refine ⟨c4_factor.1, ?_⟩
  rw [c4_factor.2]
  have := Real.pi_pos
  exact mul_le_mul_of_nonneg_left (K_lower_bound hφ).2 (by positivity)

end HRT
