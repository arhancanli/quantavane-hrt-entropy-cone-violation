import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The constant of eq. (4)

The lower bound for the coefficient `c_4` in Theorem 2 contains `132 ln 2 - 91`. It is positive, with rational bounds.
-/

namespace HRT

/-- `0.4954 < 132 ln 2 - 91 < 0.4955`. -/
theorem constant_bounds : (4954 / 10000 : ℝ) < 132 * Real.log 2 - 91 ∧ 132 * Real.log 2 - 91 < 4955 / 10000 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  norm_num at h1 h2 ⊢
  constructor <;> linarith

/-- The constant in the lower bound for `c_4` is positive. -/
theorem constant_pos : 0 < 132 * Real.log 2 - 91 := lt_trans (by norm_num) constant_bounds.1

/-- The factor of `<bc><ad>` in eq. (4) is positive, and it is `144/π^4` times the value `π (11 ln 2 - 91/12)` given for
`K(0)` in Section 6. -/
theorem c4_factor : 0 < 12 / Real.pi ^ 3 * (132 * Real.log 2 - 91) ∧
    12 / Real.pi ^ 3 * (132 * Real.log 2 - 91) = 144 / Real.pi ^ 4 * (Real.pi * (11 * Real.log 2 - 91 / 12)) := by
  have hpi := Real.pi_pos
  refine ⟨mul_pos (by positivity) constant_pos, ?_⟩
  field_simp
  ring

/-- `0.1297 < π (11 ln 2 - 91/12) < 0.1298`. -/
theorem K0_value_bounds : (1297 / 10000 : ℝ) < Real.pi * (11 * Real.log 2 - 91 / 12) ∧
    Real.pi * (11 * Real.log 2 - 91 / 12) < 1298 / 10000 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have h3 := Real.pi_gt_d6
  have h4 := Real.pi_lt_d6
  norm_num at h1 h2 h3 h4 ⊢
  constructor <;> nlinarith

end HRT
