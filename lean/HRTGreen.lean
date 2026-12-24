import HRTGeodesic

/-!
# Green's identity for the kernels: from the gradients of eq. (22) to the shear of eq. (25)

`N(z, s) = z³/(z² + s²)²` is the kernel of the extension without the factor `2/π`. For four sources the identity
`∫ z⁻² (∇N_B·∇N_C)(∇N_A·∇N_D) = ∫ z⁻² N_A N_D σ_B:σ_C` over the half plane is proved with a vector field whose divergence
is twice the difference of the two integrands (`green_point`). All terms are bounded by a multiple of the dominating
function `dom`, because they are homogeneous.
-/

open MeasureTheory Set Real Filter
open scoped Topology

namespace HRT

/-! ## Monomials and their derivatives -/

/-- `z^k s^j / (z² + s²)^m`. -/
noncomputable def mon (k j m : ℕ) (z s : ℝ) : ℝ := z ^ k * s ^ j * ((z ^ 2 + s ^ 2) ^ m)⁻¹

theorem mon_key (r : ℝ) (hr : r ≠ 0) (m : ℕ) : ((r ^ m) ^ 2)⁻¹ * (m * r ^ (m - 1)) = m * (r ^ (m + 1))⁻¹ := by
  rcases m with _ | m
  · simp
  · have h1 : r ^ (m + 1) ≠ 0 := pow_ne_zero _ hr
    have h2 : r ^ (m + 1 + 1) ≠ 0 := pow_ne_zero _ hr
    rw [Nat.add_sub_cancel, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h1), ← mul_assoc, ← div_eq_mul_inv, eq_div_iff h2]
    ring

theorem mon_dz (k j m : ℕ) {z s : ℝ} (hr : z ^ 2 + s ^ 2 ≠ 0) :
    HasDerivAt (fun z => mon k j m z s) (k * mon (k - 1) j m z s - 2 * m * mon (k + 1) j (m + 1) z s) z := by
  have h1 : HasDerivAt (fun z : ℝ => z ^ 2 + s ^ 2) (2 * z) z := by simpa using (hasDerivAt_pow 2 z).add_const (s ^ 2)
  have h2 : HasDerivAt (fun z : ℝ => (z ^ 2 + s ^ 2) ^ m) (m * (z ^ 2 + s ^ 2) ^ (m - 1) * (2 * z)) z :=
    (hasDerivAt_pow m (z ^ 2 + s ^ 2)).comp z h1
  have h3 := (hasDerivAt_inv (pow_ne_zero m hr)).comp z h2
  have h4 := ((hasDerivAt_pow k z).mul_const (s ^ j)).fun_mul h3
  refine HasDerivAt.congr_deriv (f := fun z => mon k j m z s) h4 ?_
  have e := mon_key _ hr m
  simp only [mon, Function.comp_apply]
  linear_combination (-(z ^ k * s ^ j * 2 * z)) * e

theorem mon_ds (k j m : ℕ) {z s : ℝ} (hr : z ^ 2 + s ^ 2 ≠ 0) :
    HasDerivAt (fun s => mon k j m z s) (j * mon k (j - 1) m z s - 2 * m * mon k (j + 1) (m + 1) z s) s := by
  have h1 : HasDerivAt (fun s : ℝ => z ^ 2 + s ^ 2) (2 * s) s := by simpa using (hasDerivAt_pow 2 s).const_add (z ^ 2)
  have h2 : HasDerivAt (fun s : ℝ => (z ^ 2 + s ^ 2) ^ m) (m * (z ^ 2 + s ^ 2) ^ (m - 1) * (2 * s)) s :=
    (hasDerivAt_pow m (z ^ 2 + s ^ 2)).comp s h1
  have h3 := (hasDerivAt_inv (pow_ne_zero m hr)).comp s h2
  have h4 := ((hasDerivAt_pow j s).const_mul (z ^ k)).fun_mul h3
  refine HasDerivAt.congr_deriv (f := fun s => mon k j m z s) h4 ?_
  have e := mon_key _ hr m
  simp only [mon, Function.comp_apply]
  linear_combination (-(z ^ k * s ^ j * 2 * s)) * e

/-! ## The kernel and its derivatives -/

noncomputable def N0 (z s : ℝ) : ℝ := mon 3 0 2 z s
noncomputable def Nz (z s : ℝ) : ℝ := 3 * mon 2 0 2 z s - 4 * mon 4 0 3 z s
noncomputable def Ny (z s : ℝ) : ℝ := -4 * mon 3 1 3 z s
noncomputable def Nzz (z s : ℝ) : ℝ := 6 * mon 1 0 2 z s - 28 * mon 3 0 3 z s + 24 * mon 5 0 4 z s
noncomputable def Nzy (z s : ℝ) : ℝ := -12 * mon 2 1 3 z s + 24 * mon 4 1 4 z s
noncomputable def Nzzz (z s : ℝ) : ℝ :=
  6 * mon 0 0 2 z s - 108 * mon 2 0 3 z s + 288 * mon 4 0 4 z s - 192 * mon 6 0 5 z s
noncomputable def Nzzy (z s : ℝ) : ℝ := -24 * mon 1 1 3 z s + 168 * mon 3 1 4 z s - 192 * mon 5 1 5 z s

section Derivatives

variable {z s : ℝ}

theorem N0_dz (hr : z ^ 2 + s ^ 2 ≠ 0) : HasDerivAt (fun z => N0 z s) (Nz z s) z := by
  refine HasDerivAt.congr_deriv (f := fun z => N0 z s) (mon_dz 3 0 2 hr) ?_
  simp only [Nz, mon]; norm_num

theorem Nz_dz (hr : z ^ 2 + s ^ 2 ≠ 0) : HasDerivAt (fun z => Nz z s) (Nzz z s) z := by
  refine HasDerivAt.congr_deriv (f := fun z => Nz z s)
    (((mon_dz 2 0 2 hr).const_mul 3).fun_sub ((mon_dz 4 0 3 hr).const_mul 4)) ?_
  simp only [Nzz, mon]; norm_num; ring

theorem Ny_dz (hr : z ^ 2 + s ^ 2 ≠ 0) : HasDerivAt (fun z => Ny z s) (Nzy z s) z := by
  refine HasDerivAt.congr_deriv (f := fun z => Ny z s) ((mon_dz 3 1 3 hr).const_mul (-4)) ?_
  simp only [Nzy, mon]; norm_num; ring

theorem Nzz_dz (hr : z ^ 2 + s ^ 2 ≠ 0) : HasDerivAt (fun z => Nzz z s) (Nzzz z s) z := by
  refine HasDerivAt.congr_deriv (f := fun z => Nzz z s)
    ((((mon_dz 1 0 2 hr).const_mul 6).fun_sub ((mon_dz 3 0 3 hr).const_mul 28)).fun_add ((mon_dz 5 0 4 hr).const_mul 24)) ?_
  simp only [Nzzz, mon]; norm_num; ring

theorem Nzy_dz (hr : z ^ 2 + s ^ 2 ≠ 0) : HasDerivAt (fun z => Nzy z s) (Nzzy z s) z := by
  refine HasDerivAt.congr_deriv (f := fun z => Nzy z s)
    (((mon_dz 2 1 3 hr).const_mul (-12)).fun_add ((mon_dz 4 1 4 hr).const_mul 24)) ?_
  simp only [Nzzy, mon]; norm_num; ring

theorem N0_ds (hr : z ^ 2 + s ^ 2 ≠ 0) : HasDerivAt (fun s => N0 z s) (Ny z s) s := by
  refine HasDerivAt.congr_deriv (f := fun s => N0 z s) (mon_ds 3 0 2 hr) ?_
  simp only [Ny, mon]; norm_num

theorem Nz_ds (hr : z ^ 2 + s ^ 2 ≠ 0) : HasDerivAt (fun s => Nz z s) (Nzy z s) s := by
  refine HasDerivAt.congr_deriv (f := fun s => Nz z s)
    (((mon_ds 2 0 2 hr).const_mul 3).fun_sub ((mon_ds 4 0 3 hr).const_mul 4)) ?_
  simp only [Nzy, mon]; norm_num; ring

theorem Ny_ds (hz : z ≠ 0) (hr : z ^ 2 + s ^ 2 ≠ 0) : HasDerivAt (fun s => Ny z s) (2 * Nz z s / z - Nzz z s) s := by
  refine HasDerivAt.congr_deriv (f := fun s => Ny z s) ((mon_ds 3 1 3 hr).const_mul (-4)) ?_
  simp only [Nz, Nzz, mon]; norm_num; field_simp; ring

theorem Nzz_ds (hr : z ^ 2 + s ^ 2 ≠ 0) : HasDerivAt (fun s => Nzz z s) (Nzzy z s) s := by
  refine HasDerivAt.congr_deriv (f := fun s => Nzz z s)
    ((((mon_ds 1 0 2 hr).const_mul 6).fun_sub ((mon_ds 3 0 3 hr).const_mul 28)).fun_add ((mon_ds 5 0 4 hr).const_mul 24)) ?_
  simp only [Nzzy, mon]; norm_num; ring

theorem Nzy_ds (hz : z ≠ 0) (hr : z ^ 2 + s ^ 2 ≠ 0) :
    HasDerivAt (fun s => Nzy z s) (-2 * Nz z s / z ^ 2 + 2 * Nzz z s / z - Nzzz z s) s := by
  refine HasDerivAt.congr_deriv (f := fun s => Nzy z s)
    (((mon_ds 2 1 3 hr).const_mul (-12)).fun_add ((mon_ds 4 1 4 hr).const_mul 24)) ?_
  simp only [Nz, Nzz, Nzzz, mon]; norm_num; field_simp; ring

end Derivatives

/-! ## Jets and the vector field -/

/-- Value and derivatives of a kernel at a point. The other derivatives follow from `f_yy = (2/z) f_z - f_zz`. -/
@[ext] structure Jet where
  f : ℝ
  z : ℝ
  y : ℝ
  zz : ℝ
  zy : ℝ
  zzz : ℝ
  zzy : ℝ

noncomputable def Jet.yy (w : ℝ) (P : Jet) : ℝ := 2 * P.z / w - P.zz
noncomputable def Jet.zyy (w : ℝ) (P : Jet) : ℝ := -2 * P.z / w ^ 2 + 2 * P.zz / w - P.zzz
noncomputable def Jet.yyy (w : ℝ) (P : Jet) : ℝ := 2 * P.zy / w - P.zzy

/-- `∇f · ∇g`. -/
def gg (P Q : Jet) : ℝ := P.z * Q.z + P.y * Q.y
def ggz (P Q : Jet) : ℝ := P.zz * Q.z + P.z * Q.zz + (P.zy * Q.y + P.y * Q.zy)
noncomputable def ggy (w : ℝ) (P Q : Jet) : ℝ := P.zy * Q.z + P.z * Q.zy + (P.yy w * Q.y + P.y * Q.yy w)
def ggzz (P Q : Jet) : ℝ :=
  P.zzz * Q.z + 2 * P.zz * Q.zz + P.z * Q.zzz + (P.zzy * Q.y + 2 * P.zy * Q.zy + P.y * Q.zzy)
noncomputable def ggyy (w : ℝ) (P Q : Jet) : ℝ :=
  P.zyy w * Q.z + 2 * P.zy * Q.zy + P.z * Q.zyy w + (P.yyy w * Q.y + 2 * P.yy w * Q.yy w + P.y * Q.yyy w)
def hh (P Q : Jet) : ℝ := P.f * Q.f
def hhz (P Q : Jet) : ℝ := P.z * Q.f + P.f * Q.z
def hhy (P Q : Jet) : ℝ := P.y * Q.f + P.f * Q.y
def hhzz (P Q : Jet) : ℝ := P.zz * Q.f + 2 * P.z * Q.z + P.f * Q.zz
noncomputable def hhyy (w : ℝ) (P Q : Jet) : ℝ := P.yy w * Q.f + 2 * P.y * Q.y + P.f * Q.yy w

/-- `σ[f] : σ[g]`, with `σ` the trace-free part of the matrix of second derivatives: its components are
`(f_zz - f_yy)/2 = f_zz - f_z/z` and `f_zy`. -/
noncomputable def ss (w : ℝ) (P Q : Jet) : ℝ := 2 * ((P.zz - P.z / w) * (Q.zz - Q.z / w) + P.zy * Q.zy)

noncomputable def Vz (w : ℝ) (A B C D : Jet) : ℝ := (w ^ 2)⁻¹ * (gg B C * hhz A D - hh A D * ggz B C)
noncomputable def Vy (w : ℝ) (A B C D : Jet) : ℝ := (w ^ 2)⁻¹ * (gg B C * hhy A D - hh A D * ggy w B C)
noncomputable def dVz (w : ℝ) (A B C D : Jet) : ℝ :=
  -2 * (w ^ 3)⁻¹ * (gg B C * hhz A D - hh A D * ggz B C) + (w ^ 2)⁻¹ * (gg B C * hhzz A D - hh A D * ggzz B C)
noncomputable def dVy (w : ℝ) (A B C D : Jet) : ℝ := (w ^ 2)⁻¹ * (gg B C * hhyy w A D - hh A D * ggyy w B C)

/-- Integrand with the gradients, eq. (22). -/
noncomputable def I1 (w : ℝ) (A B C D : Jet) : ℝ := (w ^ 2)⁻¹ * (gg B C * gg A D)

/-- Integrand with the shears. -/
noncomputable def I2 (w : ℝ) (A B C D : Jet) : ℝ := (w ^ 2)⁻¹ * (hh A D * ss w B C)

/-- The divergence of the vector field. -/
theorem div_identity {w : ℝ} (hw : w ≠ 0) (A B C D : Jet) :
    dVz w A B C D + dVy w A B C D = 2 * (I1 w A B C D - I2 w A B C D) := by
  simp only [dVz, dVy, I1, I2, gg, ggz, ggzz, ggyy, hh, hhz, hhzz, hhyy, ss, Jet.yy, Jet.zyy, Jet.yyy]
  field_simp
  ring

/-! ## Homogeneity and bounds -/

/-- Scaling of a jet. -/
def Jet.scale (w q : ℝ) (n : Jet) : Jet :=
  ⟨w ^ 3 * q * n.f, w ^ 2 * q * n.z, w ^ 2 * q * n.y, w * q * n.zz, w * q * n.zy, q * n.zzz, q * n.zzy⟩

/-- The jet of the kernel in the bounded variables `c = z²/(z²+s²)`, `e = zs/(z²+s²)`. -/
def sj (v : ℝ × ℝ) : Jet :=
  ⟨1, 3 - 4 * v.1, -4 * v.2, 6 - 28 * v.1 + 24 * v.1 ^ 2, v.2 * (-12 + 24 * v.1),
    6 - 108 * v.1 + 288 * v.1 ^ 2 - 192 * v.1 ^ 3, v.2 * (-24 + 168 * v.1 - 192 * v.1 ^ 2)⟩

/-- The jet of the kernel. -/
noncomputable def jet (z s : ℝ) : Jet := ⟨N0 z s, Nz z s, Ny z s, Nzz z s, Nzy z s, Nzzz z s, Nzzy z s⟩

noncomputable def ce (z s : ℝ) : ℝ × ℝ := (z ^ 2 / (z ^ 2 + s ^ 2), z * s / (z ^ 2 + s ^ 2))

/-- `(z² + s²)⁻²`. -/
noncomputable def qq (z s : ℝ) : ℝ := ((z ^ 2 + s ^ 2) ^ 2)⁻¹

theorem jet_eq {z s : ℝ} (hz : 0 < z) : jet z s = Jet.scale z (qq z s) (sj (ce z s)) := by
  have hr : 0 < z ^ 2 + s ^ 2 := by positivity
  ext <;> simp only [jet, Jet.scale, sj, ce, qq, N0, Nz, Ny, Nzz, Nzy, Nzzz, Nzzy, mon] <;> field_simp <;> ring

theorem ce_mem {z s : ℝ} (hz : 0 < z) : ce z s ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  have hr : 0 < z ^ 2 + s ^ 2 := by positivity
  refine ⟨⟨by simp only [ce]; positivity, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [ce]
  · rw [div_le_one hr]; nlinarith [sq_nonneg s]
  · rw [le_div_iff₀ hr]; nlinarith [sq_nonneg (z + s), sq_nonneg z, sq_nonneg s]
  · rw [div_le_one hr]; nlinarith [sq_nonneg (z - s), sq_nonneg z, sq_nonneg s]

/-- A term that is homogeneous of degree `n` is bounded by `M zⁿ q_A q_B q_C q_D`. -/
theorem jet_bound (X : ℝ → Jet → Jet → Jet → Jet → ℝ) (n : ℕ)
    (hX : ∀ (w qa qb qc qd : ℝ) (A B C D : Jet), 0 < w → X w (A.scale w qa) (B.scale w qb) (C.scale w qc) (D.scale w qd)
      = w ^ n * (qa * qb * qc * qd) * X 1 A B C D)
    (hc : Continuous fun v : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      X 1 (sj v.1.1) (sj v.1.2) (sj v.2.1) (sj v.2.2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z sa sb sc sd : ℝ, 0 < z → |X z (jet z sa) (jet z sb) (jet z sc) (jet z sd)|
      ≤ M * (z ^ n * (qq z sa * qq z sb * qq z sc * qq z sd)) := by
  have hI : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := ((hI.prod hI).prod (hI.prod hI)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|M|, abs_nonneg M, fun z sa sb sc sd hz => ?_⟩
  have hq : ∀ s, 0 ≤ qq z s := fun s => by unfold qq; positivity
  have h0 : 0 ≤ z ^ n * (qq z sa * qq z sb * qq z sc * qq z sd) := by
    have := hq sa
    have := hq sb
    have := hq sc
    have := hq sd
    positivity
  rw [jet_eq hz, jet_eq hz, jet_eq hz, jet_eq hz, hX _ _ _ _ _ _ _ _ _ hz, abs_mul, abs_of_nonneg h0, mul_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_abs_self M)) h0
  exact hM ((ce z sa, ce z sb), (ce z sc, ce z sd)) ⟨⟨ce_mem hz, ce_mem hz⟩, ⟨ce_mem hz, ce_mem hz⟩⟩

theorem bound_Vz : ∃ M : ℝ, 0 ≤ M ∧ ∀ z sa sb sc sd : ℝ, 0 < z → |Vz z (jet z sa) (jet z sb) (jet z sc) (jet z sd)|
    ≤ M * (z ^ 7 * (qq z sa * qq z sb * qq z sc * qq z sd)) := by
  refine jet_bound Vz 7 (fun w qa qb qc qd A B C D hw => ?_) ?_
  · simp only [Vz, gg, ggz, hh, hhz, Jet.scale]; field_simp
  · simp only [Vz, gg, ggz, hh, hhz, sj]; fun_prop

theorem bound_Vy : ∃ M : ℝ, 0 ≤ M ∧ ∀ z sa sb sc sd : ℝ, 0 < z → |Vy z (jet z sa) (jet z sb) (jet z sc) (jet z sd)|
    ≤ M * (z ^ 7 * (qq z sa * qq z sb * qq z sc * qq z sd)) := by
  refine jet_bound Vy 7 (fun w qa qb qc qd A B C D hw => ?_) ?_
  · simp only [Vy, gg, ggy, hh, hhy, Jet.yy, Jet.scale]; field_simp
  · simp only [Vy, gg, ggy, hh, hhy, Jet.yy, sj]; fun_prop

theorem bound_dVz : ∃ M : ℝ, 0 ≤ M ∧ ∀ z sa sb sc sd : ℝ, 0 < z → |dVz z (jet z sa) (jet z sb) (jet z sc) (jet z sd)|
    ≤ M * (z ^ 6 * (qq z sa * qq z sb * qq z sc * qq z sd)) := by
  refine jet_bound dVz 6 (fun w qa qb qc qd A B C D hw => ?_) ?_
  · simp only [dVz, gg, ggz, ggzz, hh, hhz, hhzz, Jet.scale]; field_simp
  · simp only [dVz, gg, ggz, ggzz, hh, hhz, hhzz, sj]; fun_prop

theorem bound_dVy : ∃ M : ℝ, 0 ≤ M ∧ ∀ z sa sb sc sd : ℝ, 0 < z → |dVy z (jet z sa) (jet z sb) (jet z sc) (jet z sd)|
    ≤ M * (z ^ 6 * (qq z sa * qq z sb * qq z sc * qq z sd)) := by
  refine jet_bound dVy 6 (fun w qa qb qc qd A B C D hw => ?_) ?_
  · simp only [dVy, gg, ggyy, hh, hhyy, Jet.yy, Jet.zyy, Jet.yyy, Jet.scale]; field_simp
  · simp only [dVy, gg, ggyy, hh, hhyy, Jet.yy, Jet.zyy, Jet.yyy, sj]; fun_prop

theorem bound_I1 : ∃ M : ℝ, 0 ≤ M ∧ ∀ z sa sb sc sd : ℝ, 0 < z → |I1 z (jet z sa) (jet z sb) (jet z sc) (jet z sd)|
    ≤ M * (z ^ 6 * (qq z sa * qq z sb * qq z sc * qq z sd)) := by
  refine jet_bound I1 6 (fun w qa qb qc qd A B C D hw => ?_) ?_
  · simp only [I1, gg, Jet.scale]; field_simp
  · simp only [I1, gg, sj]; fun_prop

theorem bound_I2 : ∃ M : ℝ, 0 ≤ M ∧ ∀ z sa sb sc sd : ℝ, 0 < z → |I2 z (jet z sa) (jet z sb) (jet z sc) (jet z sd)|
    ≤ M * (z ^ 6 * (qq z sa * qq z sb * qq z sc * qq z sd)) := by
  refine jet_bound I2 6 (fun w qa qb qc qd A B C D hw => ?_) ?_
  · simp only [I2, hh, ss, Jet.scale]; field_simp
  · simp only [I2, hh, ss, sj]; fun_prop

theorem dom_eq (A B C D : ℝ) {x : ℝ × ℝ} (hx : 0 < x.1) :
    dom A B C D x = x.1 ^ 6 * (qq x.1 (x.2 - A) * qq x.1 (x.2 - B) * qq x.1 (x.2 - C) * qq x.1 (x.2 - D)) := by
  simp only [dom, rho, qq]
  field_simp

/-! ## The vector field along the two directions -/

theorem Vz_deriv (A B C D : ℝ) {z y : ℝ} (hz : 0 < z) :
    HasDerivAt (fun z => Vz z (jet z (y - A)) (jet z (y - B)) (jet z (y - C)) (jet z (y - D)))
      (dVz z (jet z (y - A)) (jet z (y - B)) (jet z (y - C)) (jet z (y - D))) z := by
  have hr : ∀ s : ℝ, z ^ 2 + s ^ 2 ≠ 0 := fun s => by positivity
  have hw : HasDerivAt (fun z : ℝ => (z ^ 2)⁻¹) (-2 * (z ^ 3)⁻¹) z := by
    have h0 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    refine HasDerivAt.congr_deriv (f := fun z : ℝ => (z ^ 2)⁻¹) (h0.inv (pow_ne_zero 2 hz.ne')) ?_
    field_simp
  have hg := ((Nz_dz (hr (y - B))).fun_mul (Nz_dz (hr (y - C)))).fun_add ((Ny_dz (hr (y - B))).fun_mul (Ny_dz (hr (y - C))))
  have hh1 := (N0_dz (hr (y - A))).fun_mul (N0_dz (hr (y - D)))
  have hhz1 := ((Nz_dz (hr (y - A))).fun_mul (N0_dz (hr (y - D)))).fun_add ((N0_dz (hr (y - A))).fun_mul (Nz_dz (hr (y - D))))
  have hgz := (((Nzz_dz (hr (y - B))).fun_mul (Nz_dz (hr (y - C)))).fun_add
    ((Nz_dz (hr (y - B))).fun_mul (Nzz_dz (hr (y - C))))).fun_add
    (((Nzy_dz (hr (y - B))).fun_mul (Ny_dz (hr (y - C)))).fun_add ((Ny_dz (hr (y - B))).fun_mul (Nzy_dz (hr (y - C)))))
  refine HasDerivAt.congr_deriv
    (f := fun z => Vz z (jet z (y - A)) (jet z (y - B)) (jet z (y - C)) (jet z (y - D)))
    (hw.fun_mul ((hg.fun_mul hhz1).fun_sub (hh1.fun_mul hgz))) ?_
  simp only [dVz, gg, ggz, ggzz, hh, hhz, hhzz, jet]
  ring

theorem Vy_deriv (A B C D : ℝ) {z y : ℝ} (hz : 0 < z) :
    HasDerivAt (fun y => Vy z (jet z (y - A)) (jet z (y - B)) (jet z (y - C)) (jet z (y - D)))
      (dVy z (jet z (y - A)) (jet z (y - B)) (jet z (y - C)) (jet z (y - D))) y := by
  have hr : ∀ s : ℝ, z ^ 2 + s ^ 2 ≠ 0 := fun s => by positivity
  have k0 : ∀ p, HasDerivAt (fun y => N0 z (y - p)) (Ny z (y - p)) y := fun p => (N0_ds (hr (y - p))).comp_sub_const y p
  have kz : ∀ p, HasDerivAt (fun y => Nz z (y - p)) (Nzy z (y - p)) y := fun p => (Nz_ds (hr (y - p))).comp_sub_const y p
  have ky : ∀ p, HasDerivAt (fun y => Ny z (y - p)) (2 * Nz z (y - p) / z - Nzz z (y - p)) y := fun p =>
    (Ny_ds hz.ne' (hr (y - p))).comp_sub_const y p
  have kzz : ∀ p, HasDerivAt (fun y => Nzz z (y - p)) (Nzzy z (y - p)) y := fun p =>
    (Nzz_ds (hr (y - p))).comp_sub_const y p
  have kzy : ∀ p, HasDerivAt (fun y => Nzy z (y - p))
      (-2 * Nz z (y - p) / z ^ 2 + 2 * Nzz z (y - p) / z - Nzzz z (y - p)) y := fun p =>
    (Nzy_ds hz.ne' (hr (y - p))).comp_sub_const y p
  have kyy : ∀ p, HasDerivAt (fun y => 2 * Nz z (y - p) / z - Nzz z (y - p)) (2 * Nzy z (y - p) / z - Nzzy z (y - p)) y :=
    fun p => (((kz p).const_mul 2).div_const z).fun_sub (kzz p)
  have hg := ((kz B).fun_mul (kz C)).fun_add ((ky B).fun_mul (ky C))
  have hh1 := (k0 A).fun_mul (k0 D)
  have hhy1 := ((ky A).fun_mul (k0 D)).fun_add ((k0 A).fun_mul (ky D))
  have hgy := (((kzy B).fun_mul (kz C)).fun_add ((kz B).fun_mul (kzy C))).fun_add
    (((kyy B).fun_mul (ky C)).fun_add ((ky B).fun_mul (kyy C)))
  refine HasDerivAt.congr_deriv
    (f := fun y => Vy z (jet z (y - A)) (jet z (y - B)) (jet z (y - C)) (jet z (y - D)))
    (((hg.fun_mul hhy1).fun_sub (hh1.fun_mul hgy)).const_mul (z ^ 2)⁻¹) ?_
  simp only [dVy, gg, ggyy, hh, hhyy, jet, Jet.yy, Jet.zyy, Jet.yyy]
  ring

theorem qq_le (z s : ℝ) (hz : 0 < z) : qq z s ≤ (z ^ 4)⁻¹ := by
  unfold qq
  refine inv_anti₀ (by positivity) ?_
  nlinarith [mul_nonneg (sq_nonneg z) (sq_nonneg s), sq_nonneg (s ^ 2)]

theorem qq_nonneg (z s : ℝ) : 0 ≤ qq z s := by unfold qq; positivity

/-- Along the vertical lines that do not end in a source the integral of the divergence part vanishes. -/
theorem slice_z (A B C D : ℝ) {y : ℝ} (hA : y ≠ A) (hB : y ≠ B) (hC : y ≠ C) (hD : y ≠ D)
    (hi : IntegrableOn (fun z => dVz z (jet z (y - A)) (jet z (y - B)) (jet z (y - C)) (jet z (y - D))) (Ioi 0)) :
    ∫ z in Ioi (0 : ℝ), dVz z (jet z (y - A)) (jet z (y - B)) (jet z (y - C)) (jet z (y - D)) = 0 := by
  obtain ⟨M, hM0, hM⟩ := bound_Vz
  set f : ℝ → ℝ := fun z => Vz z (jet z (y - A)) (jet z (y - B)) (jet z (y - C)) (jet z (y - D)) with hf
  have f0 : f 0 = 0 := by simp [hf, Vz]
  have hb : ∀ z, 0 ≤ z → |f z| ≤ M * (z ^ 7 * (qq z (y - A) * qq z (y - B) * qq z (y - C) * qq z (y - D))) := by
    intro z hz
    rcases hz.eq_or_lt with h | h
    · rw [← h, f0]; simp
    · exact hM z _ _ _ _ h
  have hq : ∀ s : ℝ, s ≠ 0 → ContinuousAt (fun z => qq z s) 0 := by
    intro s hs
    unfold qq
    exact ContinuousAt.inv₀ (Continuous.continuousAt (by fun_prop)) (by positivity)
  have hc : ContinuousWithinAt f (Ici 0) 0 := by
    unfold ContinuousWithinAt
    rw [f0]
    refine squeeze_zero_norm' (a := fun z => M * (z ^ 7 * (qq z (y - A) * qq z (y - B) * qq z (y - C) * qq z (y - D)))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz using hb z hz
    · have h1 : ContinuousAt (fun z => M * (z ^ 7 * (qq z (y - A) * qq z (y - B) * qq z (y - C) * qq z (y - D)))) 0 :=
        continuousAt_const.mul ((continuousAt_id.pow 7).mul ((((hq _ (sub_ne_zero.2 hA)).mul (hq _ (sub_ne_zero.2 hB))).mul
          (hq _ (sub_ne_zero.2 hC))).mul (hq _ (sub_ne_zero.2 hD))))
      have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
      simpa using h2
  have ht : Tendsto f atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun z => M * z⁻¹) ?_ (by simpa using tendsto_inv_atTop_zero.const_mul M)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hz0 : 0 < z := by linarith
    refine (hb z hz0.le).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    have q1 := qq_le z (y - A) hz0
    have q2 := qq_le z (y - B) hz0
    have q3 := qq_le z (y - C) hz0
    have q4 := qq_le z (y - D) hz0
    have n1 := qq_nonneg z (y - A)
    have n2 := qq_nonneg z (y - B)
    have n3 := qq_nonneg z (y - C)
    have n4 := qq_nonneg z (y - D)
    calc z ^ 7 * (qq z (y - A) * qq z (y - B) * qq z (y - C) * qq z (y - D))
        ≤ z ^ 7 * ((z ^ 4)⁻¹ * (z ^ 4)⁻¹ * (z ^ 4)⁻¹ * (z ^ 4)⁻¹) := by gcongr
      _ = (z ^ 9)⁻¹ := by field_simp
      _ ≤ z⁻¹ := inv_anti₀ hz0 (le_self_pow₀ hz (by norm_num))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc (fun z hz => Vz_deriv A B C D hz) hi ht
  rw [h, f0, sub_zero]

theorem tendsto_qq {l : Filter ℝ} {z A : ℝ} (h : Tendsto (fun y : ℝ => |y - A|) l atTop) :
    Tendsto (fun y => qq z (y - A)) l (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => (z ^ 2 + |y - A| ^ 2) ^ 2) l atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop two_ne_zero).comp h))
  refine (tendsto_inv_atTop_zero.comp h1).congr fun y => ?_
  simp only [Function.comp_apply, sq_abs, qq]

/-- Along the horizontal lines the integral of the divergence part vanishes. -/
theorem slice_y (A B C D : ℝ) {z : ℝ} (hz : 0 < z)
    (hi : Integrable fun y => dVy z (jet z (y - A)) (jet z (y - B)) (jet z (y - C)) (jet z (y - D))) :
    ∫ y, dVy z (jet z (y - A)) (jet z (y - B)) (jet z (y - C)) (jet z (y - D)) = 0 := by
  obtain ⟨M, hM0, hM⟩ := bound_Vy
  have key : ∀ l : Filter ℝ, Tendsto (fun y : ℝ => |y - A|) l atTop →
      Tendsto (fun y => Vy z (jet z (y - A)) (jet z (y - B)) (jet z (y - C)) (jet z (y - D))) l (𝓝 0) := by
    intro l hl
    refine squeeze_zero_norm (a := fun y => M * (z ^ 7 * ((z ^ 4)⁻¹ * (z ^ 4)⁻¹ * (z ^ 4)⁻¹)) * qq z (y - A)) ?_
      (by simpa using (tendsto_qq (z := z) hl).const_mul (M * (z ^ 7 * ((z ^ 4)⁻¹ * (z ^ 4)⁻¹ * (z ^ 4)⁻¹))))
    intro y
    refine (hM z _ _ _ _ hz).trans ?_
    have q2 := qq_le z (y - B) hz
    have q3 := qq_le z (y - C) hz
    have q4 := qq_le z (y - D) hz
    have n1 := qq_nonneg z (y - A)
    have n2 := qq_nonneg z (y - B)
    have n3 := qq_nonneg z (y - C)
    have n4 := qq_nonneg z (y - D)
    calc M * (z ^ 7 * (qq z (y - A) * qq z (y - B) * qq z (y - C) * qq z (y - D)))
        ≤ M * (z ^ 7 * (qq z (y - A) * (z ^ 4)⁻¹ * (z ^ 4)⁻¹ * (z ^ 4)⁻¹)) := by gcongr
      _ = _ := by ring
  have t1 : Tendsto (fun y : ℝ => |y - A|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ (-A) tendsto_id)
  have t2 : Tendsto (fun y : ℝ => |y - A|) atBot atTop :=
    tendsto_abs_atBot_atTop.comp (tendsto_atBot_add_const_right _ (-A) tendsto_id)
  have h := integral_of_hasDerivAt_of_tendsto (fun y => Vy_deriv A B C D hz) hi (key _ t2) (key _ t1)
  rw [h, sub_zero]

/-! ## Green's identity -/

theorem restrict_halfPlane : (volume : Measure (ℝ × ℝ)).restrict halfPlane = (volume.restrict (Ioi (0 : ℝ))).prod volume := by
  have h1 : halfPlane = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by ext x; simp [halfPlane]
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- A term that is a fixed function of the four jets, as a function on the half plane. -/
noncomputable def onH (X : ℝ → Jet → Jet → Jet → Jet → ℝ) (A B C D : ℝ) (x : ℝ × ℝ) : ℝ :=
  X x.1 (jet x.1 (x.2 - A)) (jet x.1 (x.2 - B)) (jet x.1 (x.2 - C)) (jet x.1 (x.2 - D))

theorem onH_integrable {X : ℝ → Jet → Jet → Jet → Jet → ℝ} {A B C D : ℝ} (hd : IntegrableOn (dom A B C D) halfPlane)
    (hm : Measurable (onH X A B C D))
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ z sa sb sc sd : ℝ, 0 < z → |X z (jet z sa) (jet z sb) (jet z sc) (jet z sd)|
      ≤ M * (z ^ 6 * (qq z sa * qq z sb * qq z sc * qq z sd))) : IntegrableOn (onH X A B C D) halfPlane := by
  obtain ⟨M, _, hM⟩ := hb
  refine Integrable.mono' (hd.const_mul M) hm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_halfPlane).mono fun x hx => ?_)
  have hx0 : 0 < x.1 := hx
  rw [dom_eq A B C D hx0]
  exact hM x.1 _ _ _ _ hx0

theorem measurable_dVz (A B C D : ℝ) : Measurable (onH dVz A B C D) := by
  unfold onH
  simp only [dVz, gg, ggz, ggzz, hh, hhz, hhzz, jet, N0, Nz, Ny, Nzz, Nzy, Nzzz, Nzzy, mon]
  fun_prop

theorem measurable_dVy (A B C D : ℝ) : Measurable (onH dVy A B C D) := by
  unfold onH
  simp only [dVy, gg, ggyy, hh, hhyy, Jet.yy, Jet.zyy, Jet.yyy, jet, N0, Nz, Ny, Nzz, Nzy, Nzzz, Nzzy, mon]
  fun_prop

theorem measurable_I1 (A B C D : ℝ) : Measurable (onH I1 A B C D) := by
  unfold onH
  simp only [I1, gg, jet, Nz, Ny, mon]
  fun_prop

theorem measurable_I2 (A B C D : ℝ) : Measurable (onH I2 A B C D) := by
  unfold onH
  simp only [I2, hh, ss, jet, N0, Nz, Nzz, Nzy, mon]
  fun_prop

/-- **Green's identity for four sources.** The only condition is that the dominating function is integrable. -/
theorem green_point {A B C D : ℝ} (hd : IntegrableOn (dom A B C D) halfPlane) :
    ∫ x in halfPlane, onH I1 A B C D x = ∫ x in halfPlane, onH I2 A B C D x := by
  have i1 := onH_integrable hd (measurable_I1 A B C D) bound_I1
  have i2 := onH_integrable hd (measurable_I2 A B C D) bound_I2
  have i3 := onH_integrable hd (measurable_dVz A B C D) bound_dVz
  have i4 := onH_integrable hd (measurable_dVy A B C D) bound_dVy
  have e3 : ∫ x in halfPlane, onH dVz A B C D x = 0 := by
    rw [IntegrableOn, restrict_halfPlane] at i3
    rw [restrict_halfPlane, integral_prod_symm _ i3]
    refine integral_eq_zero_of_ae ?_
    have hf : ∀ᵐ y : ℝ, y ∉ ({A, B, C, D} : Set ℝ) := (Set.toFinite _).countable.ae_notMem volume
    filter_upwards [hf, i3.prod_left_ae] with y hy hyi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
    exact slice_z A B C D hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 hyi
  have e4 : ∫ x in halfPlane, onH dVy A B C D x = 0 := by
    rw [IntegrableOn, restrict_halfPlane] at i4
    rw [restrict_halfPlane, integral_prod _ i4]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, i4.prod_right_ae] with z hz hzi
    exact slice_y A B C D hz hzi
  have e : ∫ x in halfPlane, (onH dVz A B C D x + onH dVy A B C D x)
      = ∫ x in halfPlane, 2 * (onH I1 A B C D x - onH I2 A B C D x) :=
    setIntegral_congr_fun measurableSet_halfPlane fun x hx => div_identity (ne_of_gt hx) _ _ _ _
  rw [integral_add i3 i4, e3, e4, integral_const_mul, integral_sub i1 i2] at e
  linarith

/-! ## The shear of the kernel -/

theorem cos_sin_ang (p : ℝ) {x : ℝ × ℝ} (hx : 0 < x.1) :
    cos (4 * ang p x) = 1 - 8 * (ce x.1 (x.2 - p)).1 + 8 * (ce x.1 (x.2 - p)).1 ^ 2 ∧
      sin (4 * ang p x) = 4 * (ce x.1 (x.2 - p)).2 * (2 * (ce x.1 (x.2 - p)).1 - 1) := by
  set u := (x.2 - p) / x.1 with hu
  have hu0 : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have hr : 0 < x.1 ^ 2 + (x.2 - p) ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 hu0
  have h1 : cos (ang p x) ^ 2 = (ce x.1 (x.2 - p)).1 := by
    rw [ang, ← hu, Real.cos_sq_arctan, hu]; simp only [ce]; field_simp
  have h2 : sin (ang p x) * cos (ang p x) = (ce x.1 (x.2 - p)).2 := by
    have : sin (ang p x) * cos (ang p x) = u / (1 + u ^ 2) := by
      rw [ang, ← hu, Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, mul_one, Real.mul_self_sqrt hu0.le]
    rw [this, hu]; simp only [ce]; field_simp
  have e : 4 * ang p x = 2 * (2 * ang p x) := by ring
  constructor
  · rw [e, cos_two_mul, cos_two_mul, h1]; ring
  · rw [e, sin_two_mul, sin_two_mul, cos_two_mul, h1, ← h2]; ring

/-- The shear integrand is `18` times the integrand of eq. (25). -/
theorem I2_eq (A B C D : ℝ) {x : ℝ × ℝ} (hx : 0 < x.1) :
    onH I2 A B C D x = 18 * (dom A B C D x * cos (4 * (ang B x - ang C x))) := by
  obtain ⟨b1, b2⟩ := cos_sin_ang B hx
  obtain ⟨c1, c2⟩ := cos_sin_ang C hx
  rw [mul_sub, cos_sub, b1, b2, c1, c2, dom_eq A B C D hx]
  simp only [onH, I2, jet_eq hx, hh, ss, Jet.scale, sj]
  field_simp
  ring

end HRT
