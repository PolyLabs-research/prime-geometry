module

public import StripDefs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Consecutive square strips of the same sign

The integer comparisons give one-sided bounds for the growth of the
staircase LCM between successive square heights. Their exponents certify
both the sign of each strip and a lower bound on the total over four strips.
-/

public section

namespace PrimeGeometry.Layers

open Real

private theorem pos_stair (k : ℕ) : 0 < (stairPeriod k : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (stairPeriod_ne_zero k))

private theorem strip_lower {m n : ℕ}
    (h : 2^n * stairPeriod (m^2) < stairPeriod ((m+1)^2)) :
    n * (0.693 : ℝ) - 3*(2*(m:ℝ)+1) < stripChange m := by
  have h' : (2:ℝ)^n * stairPeriod (m^2) < stairPeriod ((m+1)^2) := by exact_mod_cast h
  have hp := pos_stair (m^2)
  have hlog := Real.log_lt_log (by positivity) h'
  rw [log_mul (by positivity) hp.ne', log_pow] at hlog
  have hlo := mul_le_mul_of_nonneg_left
    (show (0.693 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) n)
  unfold stripChange
  linarith only [hlog, hlo]

private theorem strip_upper {m n : ℕ}
    (h : stairPeriod ((m+1)^2) < 2^n * stairPeriod (m^2)) :
    stripChange m < n * (0.694 : ℝ) - 3*(2*(m:ℝ)+1) := by
  have h' : (stairPeriod ((m+1)^2) : ℝ) < (2:ℝ)^n * stairPeriod (m^2) := by exact_mod_cast h
  have hlog := Real.log_lt_log (pos_stair _) h'
  rw [log_mul (by positivity) (pos_stair _).ne', log_pow] at hlog
  have hhi := mul_le_mul_of_nonneg_left
    (show Real.log 2 ≤ (0.694 : ℝ) by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg (α := ℝ) n)
  unfold stripChange
  linarith only [hlog, hhi]

/-- Two consecutive strips grow more slowly than the line of slope three. -/
theorem stripChange_two_negative : stripChange 2 < 0 ∧ stripChange 3 < 0 := by
  constructor
  · exact (strip_upper (m := 2) (n := 21) (by decide +kernel)).trans (by norm_num)
  · exact (strip_upper (m := 3) (n := 30) (by decide +kernel)).trans (by norm_num)

set_option maxHeartbeats 2000000 in
private theorem strip_lower_bounds :
    5.826 < stripChange 8 ∧ 1.212 < stripChange 9 ∧
    0.063 < stripChange 10 ∧ 3.072 < stripChange 11 := by
  have h₈ := strip_lower (m := 8) (n := 82) (by decide +kernel)
  have h₉ := strip_lower (m := 9) (n := 84) (by decide +kernel)
  have h₁₀ := strip_lower (m := 10) (n := 91) (by decide +kernel)
  have h₁₁ := strip_lower (m := 11) (n := 104) (by decide +kernel)
  norm_num at h₈ h₉ h₁₀ h₁₁ ⊢
  exact ⟨h₈, h₉, h₁₀, h₁₁⟩

/-- Every strip from index 8 up to and including 11 grows faster than the line. -/
theorem stripChange_four_positive :
    0 < stripChange 8 ∧ 0 < stripChange 9 ∧ 0 < stripChange 10 ∧ 0 < stripChange 11 := by
  obtain ⟨h₈,h₉,h₁₀,h₁₁⟩ := strip_lower_bounds
  exact ⟨lt_trans (by norm_num) h₈, lt_trans (by norm_num) h₉,
    lt_trans (by norm_num) h₁₀, lt_trans (by norm_num) h₁₁⟩

/-- These four positive changes accumulate to more than ten. -/
theorem stripChange_sum_gt_ten : 10 < ∑ m ∈ Finset.Ico 8 12, stripChange m := by
  obtain ⟨h₈,h₉,h₁₀,h₁₁⟩ := strip_lower_bounds
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ]
  linarith

/-- Successive changes need not have opposite signs, even allowing a zero. -/
theorem stripChange_not_alternating :
    ¬ ∀ m : ℕ, 2 ≤ m → stripChange m * stripChange (m+1) ≤ 0 := by
  intro h
  obtain ⟨h₈, h₉, _⟩ := stripChange_four_positive
  exact (mul_pos h₈ h₉).not_ge (h 8 (by decide))

end PrimeGeometry.Layers
