module

public import Dyadic

/-!
# The two endpoint weights at the first pair

With the centre at n the other endpoints are ⌊4n/5⌋ and ⌊4n/3⌋.
Giving the lower interval twice the weight of the upper interval
keeps both the linear and square-root log-squared costs below three.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Filter

private lemma left_endpoint (n : ℕ) :
    (↑(4*n/5 : ℕ) : ℝ) ≤ 4/5 * n := by
  have h : 5 * (↑(4*n/5 : ℕ) : ℝ) ≤ 4 * n := by
    exact_mod_cast Nat.mul_div_le (4*n) 5
  linarith

private lemma right_endpoint (n : ℕ) :
    (↑(4*n/3 : ℕ) : ℝ) ≤ 4/3 * n := by
  have h : 3 * (↑(4*n/3 : ℕ) : ℝ) ≤ 4 * n := by
    exact_mod_cast Nat.mul_div_le (4*n) 3
  linarith

/-- The linear weight leaves a uniform margin, including the floors. -/
theorem first_linear_gap (n : ℕ) :
    2 * (↑(4*n/5 : ℕ) : ℝ) + (↑(4*n/3 : ℕ) : ℝ) ≤ (3 - 1/20) * n := by
  linarith [left_endpoint n, right_endpoint n, Nat.cast_nonneg (α := ℝ) n]

/-- On the larger endpoint the logarithm increases by at most 1/3.
Once log n ≥ 20, this increase costs at most a factor of 61/60. -/
theorem first_weight_gap : ∀ᶠ n : ℕ in atTop,
    2 * weight (4*n/5) + weight (4*n/3) ≤ (3 - 1/100) * weight n := by
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog.eventually (eventually_ge_atTop 20)]
    with n hn hl
  have hn₀ : 0 < (n:ℝ) := by positivity
  have hs₁ : √(↑(4*n/5 : ℕ) : ℝ) ≤ 179/200 * √(n : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity), mul_pow, sq_sqrt hn₀.le]
    linarith [left_endpoint n]
  have hs₂ : √(↑(4*n/3 : ℕ) : ℝ) ≤ 231/200 * √(n : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity), mul_pow, sq_sqrt hn₀.le]
    linarith [right_endpoint n]
  have hl₁ : log (↑(4*n/5 : ℕ) : ℝ) ≤ log (n : ℝ) :=
    log_le_log (Nat.cast_pos.mpr (by omega)) (by linarith [left_endpoint n])
  have hl₂ : log (↑(4*n/3 : ℕ) : ℝ) ≤ 61/60 * log (n : ℝ) := by
    refine (log_le_log (Nat.cast_pos.mpr (by omega)) (right_endpoint n)).trans ?_
    rw [log_mul (by norm_num) hn₀.ne']
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4/3 by norm_num)]
  have left := mul_le_mul hs₁ (pow_le_pow_left₀ (log_natCast_nonneg _) hl₁ 2)
    (sq_nonneg _) (by positivity)
  have right := mul_le_mul hs₂ (pow_le_pow_left₀ (log_natCast_nonneg _) hl₂ 2)
    (sq_nonneg _) (by positivity)
  unfold weight
  linarith only [left, right, mul_nonneg (sqrt_nonneg (n:ℝ)) (sq_nonneg (log (n:ℝ)))]

end PrimeGeometry.Layers
