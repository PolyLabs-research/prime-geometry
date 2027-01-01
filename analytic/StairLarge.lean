module

public import StairCriterion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import SchoenfeldRH.Main

/-!
# Explicit constants for the staircase error

From height 74, under RH, the two prime-counting errors together cost
less than 3/8 of the weight, and the LCM correction costs at most 3/8.
The lower bounds at heights 4 and 5 use integer comparisons alone.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real

private lemma schoenfeld_weight (hRH : RiemannHypothesis) {n : ℕ} (hn : 74 ≤ n) :
    |Chebyshev.psi ↑n - n| < weight n / 24 := by
  have hn' : (74 : ℝ) ≤ n := by exact_mod_cast hn
  have he := SchoenfeldRH.schoenfeldBoundStrict_of_riemannHypothesis hRH n (by linarith)
  exact lt_of_lt_of_le he (div_le_div_of_nonneg_left
    (weight_pos (by omega : 2 ≤ n)).le (by norm_num) (by linarith [pi_gt_three]))

/-- The large-height estimate is conditional on RH. -/
theorem large_stair_bound (hRH : RiemannHypothesis) {k : ℕ} (hk : 74 ≤ k) :
    |log (stairPeriod k) - 3*(k : ℝ)| < 3/4 * weight k := by
  have hk' : (74 : ℝ) ≤ k := by exact_mod_cast hk
  have hsize : 8 ≤ √(k : ℝ) := (lt_sqrt (by norm_num)).mpr (by linarith) |>.le
  have hcorr : log (stairLoss k) ≤ 3/8 * weight k := by
    unfold weight
    linarith only [log_loss_le_log_sq_large (by omega : 8 ≤ k),
      mul_le_mul_of_nonneg_right hsize (sq_nonneg (log (k : ℝ)))]
  have he := schoenfeld_weight hRH hk
  have he' := schoenfeld_weight hRH (by omega : 74 ≤ 2*k)
  rw [abs_lt] at he he' ⊢
  have hw := weight_double (by omega : 2 ≤ k)
  have ha := staircase_psi k
  have hb : (↑(2*k : ℕ) : ℝ) = 2 * k := by push_cast; rfl
  constructor <;> linarith [log_natCast_nonneg (stairLoss k)]

/-- The unit constant fails at height four. -/
theorem four_exceeds_unit : weight 4 < |log (stairPeriod 4) - 3*(4 : ℝ)| := by
  have hR : stairPeriod 4 = 720 := by decide +kernel
  have hs : √(4 : ℝ) = 2 := by norm_num
  have h4 : log 4 = 2 * log 2 := by
    have h := log_pow 2 2
    norm_num at h
    exact h
  have hl := log_lt_log (by norm_num) (show (720 : ℝ) < 2^10 by norm_num)
  rw [log_pow] at hl
  unfold weight
  rw [hR]
  push_cast at hl ⊢
  rw [hs, h4, lt_abs]
  right
  nlinarith [log_two_lt_d9, log_two_gt_d9]

/-- A strict lower bound at height five separates it from all later
heights under the criterion. -/
theorem five_exceeds_four_fifths :
    4/5 * weight 5 < |log (stairPeriod 5) - 3*(5 : ℝ)| := by
  have hR : stairPeriod 5 = 25200 := by decide +kernel
  have hs : √(5 : ℝ) < 9/4 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hl := log_lt_log (by norm_num) (show (25200 : ℝ)^10 < 2^147 by norm_num)
  have hk := log_lt_log (by norm_num) (show (5 : ℝ)^3 < 2^7 by norm_num)
  rw [log_pow, log_pow] at hl hk
  unfold weight
  rw [hR]
  push_cast at hl hk ⊢
  rw [lt_abs]
  right
  have hm : log 5 < 1.62 := by linarith [log_two_lt_d9]
  have hm' : log 5 ^ 2 < 1.62^2 := by
    nlinarith [log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hs.le (sq_nonneg (log 5)), log_two_lt_d9]

end PrimeGeometry.Layers
