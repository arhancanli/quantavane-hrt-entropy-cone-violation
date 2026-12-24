import HRTMain

/-!
# The hypotheses of the bound for `c₄` can be satisfied

Four hats with the centres `0, 3, 6, 9` for `b, a, c, d`.
-/

open Set Metric

namespace HRT

/-- The hat with centre `m`. -/
noncomputable def hat (m y : ℝ) : ℝ := max 0 (1 - |y - m|)

theorem hat_continuous (m : ℝ) : Continuous (hat m) := by unfold hat; fun_prop

theorem hat_support (m : ℝ) : tsupport (hat m) ⊆ Icc (m - 1) (m + 1) := by
  refine closure_minimal (fun y hy => ?_) isClosed_Icc
  by_contra h
  refine hy (max_eq_left ?_)
  have h1 : 1 ≤ |y - m| := by
    by_contra h2
    have h3 := abs_lt.1 (not_le.1 h2)
    exact h ⟨by linarith [h3.1], by linarith [h3.2]⟩
  linarith

theorem hat_compact (m : ℝ) : HasCompactSupport (hat m) := isCompact_Icc.of_isClosed_subset isClosed_closure (hat_support m)

theorem hat_ne_zero (m : ℝ) : hat m ≠ 0 := fun h => by
  have := congrFun h m
  simp [hat] at this

theorem hats_interlaced : Interlaced (hat 3) (hat 0) (hat 6) (hat 9) where
  ca := hat_continuous 3
  cb := hat_continuous 0
  cc := hat_continuous 6
  cd := hat_continuous 9
  ka := hat_compact 3
  kb := hat_compact 0
  kc := hat_compact 6
  kd := hat_compact 9
  na _ := le_max_left _ _
  nb _ := le_max_left _ _
  nc _ := le_max_left _ _
  nd _ := le_max_left _ _
  za := hat_ne_zero 3
  zb := hat_ne_zero 0
  zc := hat_ne_zero 6
  zd := hat_ne_zero 9
  hBA y hy y' hy' := by linarith [(hat_support 0 hy).2, (hat_support 3 hy').1]
  hAC y hy y' hy' := by linarith [(hat_support 3 hy).2, (hat_support 6 hy').1]
  hCD y hy y' hy' := by linarith [(hat_support 6 hy).2, (hat_support 9 hy').1]

/-- For these four bumps `c₄ > 0`. -/
theorem c4_hats_pos : 0 < c4 (hat 3) (hat 0) (hat 6) (hat 9) :=
  (c4_lower hats_interlaced).1.trans_le (c4_lower hats_interlaced).2

end HRT
