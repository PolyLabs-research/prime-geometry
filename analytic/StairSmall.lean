module

public import StairDiv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The first staircase error bounds

Taking binary logarithms of twelfth powers gives intervals of width one
twelfth of a bit. Only integer comparisons are needed for the finite check.
-/

public section

namespace PrimeGeometry.Layers

private def logLo (x : ℕ) := 693 * (x ^ 12).log2
private def logHi (x : ℕ) := 694 * ((x ^ 12).log2 + 1)
private def rootLo (k : ℕ) := Nat.sqrt (100 * k)

/-- The log bounds carry a factor of 12000, and the root bound a factor of 10.
Multiplying the desired inequality by `5 * 10 * 12000 ^ 2` clears all denominators. -/
private def checkHeight (k c : ℕ) : Bool :=
  let r := stairPeriod k
  let bound := c * rootLo k * (logLo k)^2
  let center := 3 * k * 7200000000
  decide (600000 * logHi r < center + bound ∧ center < 600000 * logLo r + bound)

set_option maxHeartbeats 2000000 in
private theorem check_heights :
    checkHeight 5 5 = true ∧
    (List.range 68).all (fun i => checkHeight (i + 6) 4) = true := by
  decide +kernel


private theorem log_bounds {x : ℕ} (hx : x ≠ 0) :
    (logLo x : ℝ) ≤ 12000 * Real.log x ∧ 12000 * Real.log x ≤ (logHi x : ℝ) := by
  let m := (x ^ 12).log2
  have hlo : (2 : ℝ)^m ≤ (x : ℝ)^12 := by
    exact_mod_cast Nat.log2_self_le (pow_ne_zero 12 hx)
  have hhi : (x : ℝ)^12 < (2 : ℝ)^(m+1) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x^12)
    rw [← Nat.log2_eq_log_two] at h
    exact_mod_cast h
  have h₁ := Real.log_le_log (by positivity) hlo
  have h₂ := Real.log_lt_log (by positivity) hhi
  rw [Real.log_pow, Real.log_pow] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left
    (show (693 : ℝ) ≤ 1000 * Real.log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) m)
  have h₄ := mul_le_mul_of_nonneg_left
    (show 1000 * Real.log 2 ≤ 694 by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg (α := ℝ) (m+1))
  change ((693 * m : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((694 * (m+1) : ℕ) : ℝ)
  push_cast at *
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

private theorem root_bound (k : ℕ) : (rootLo k : ℝ) ≤ 10 * Real.sqrt k := by
  have h : (rootLo k : ℝ) * rootLo k ≤ 100 * k := by
    exact_mod_cast Nat.sqrt_le (100 * k)
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
  nlinarith [Real.sqrt_nonneg (k : ℝ)]

private theorem bound_of_checkHeight {k c : ℕ} (hk : 0 < k) (hc : checkHeight k c = true) :
    |Real.log (stairPeriod k) - 3*(k : ℝ)| <
      (c : ℝ)/5 * (Real.sqrt (k : ℝ) * Real.log (k : ℝ)^2) := by
  simp only [checkHeight, decide_eq_true_eq] at hc
  have h : (600000 : ℝ) * logHi (stairPeriod k) <
        3 * k * 7200000000 + c * rootLo k * (logLo k : ℝ)^2 ∧
      3 * (k : ℝ) * 7200000000 <
        600000 * logLo (stairPeriod k) + c * rootLo k * (logLo k : ℝ)^2 := by
    exact_mod_cast hc
  have hbound : (c : ℝ) * rootLo k * (logLo k : ℝ)^2 ≤
      (c : ℝ) * (10 * Real.sqrt k) * (12000 * Real.log k)^2 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (root_bound k) (Nat.cast_nonneg c))
      (pow_le_pow_left₀ (Nat.cast_nonneg (logLo k)) (log_bounds hk.ne').1 2)
      (sq_nonneg _) (by positivity)
  obtain ⟨hrl, hrh⟩ := log_bounds (stairPeriod_ne_zero k)
  rw [abs_lt]
  constructor <;> linarith only [h.1, h.2, hbound, hrl, hrh]

/-- A margin of one fifth is available from height six onward in the finite range. -/
theorem small_stair_bound_tight {k : ℕ} (hk : 6 ≤ k) (hu : k < 74) :
    |Real.log (stairPeriod k) - 3*(k : ℝ)| <
      (4/5) * (Real.sqrt (k : ℝ) * Real.log (k : ℝ)^2) := by
  have h := List.all_eq_true.mp check_heights.2 (k-6) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hk] at h
  simpa only [Nat.cast_ofNat] using bound_of_checkHeight (by omega : 0 < k) h

theorem small_stair_bound {k : ℕ} (hk : 5 ≤ k) (hu : k < 74) :
    |Real.log (stairPeriod k) - 3*(k : ℝ)| < Real.sqrt (k : ℝ) * Real.log (k : ℝ)^2 := by
  rcases eq_or_lt_of_le hk with h | h
  · subst k
    simpa using bound_of_checkHeight (by decide : 0 < 5) check_heights.1
  · exact (small_stair_bound_tight h hu).trans_le
      (mul_le_of_le_one_left (by positivity) (by norm_num))

end PrimeGeometry.Layers
