module

public import CombinedSplit
public import CombinedGroup
public import CombinedWeight
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A uniform bound for the entire omitted suffix

The integer row intervals are disjoint, including at their shared
endpoints. The upper estimate telescopes all the way back to the
first omitted group. No pairing or hypothesis on prime errors is used.
-/

public section

namespace PrimeGeometry.Layers

open Real

/-- The budget at one endpoint is controlled by its integer row count. -/
theorem combinedBudget_bound (m a : ℕ) :
    combinedBudget m a ≤ (5/2 : ℝ) * (↑(m^2/a : ℕ) : ℝ) := by
  have hl : log 4 ≤ 3 / 2 := by
    have he := log_pow 2 2
    norm_num at he
    linarith only [he, log_two_lt_d9]
  have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) (m^2/a))
  unfold combinedBudget
  linarith only [h, mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) (m^2/a))]

/-- At the cutoff, W times the number of remaining rows is at most m K². -/
theorem combined_cut_rows (m a : ℕ) (ha : 1 ≤ a)
    (h : (m:ℝ) * totalCost (overlapCut m) ≤ (a:ℝ) * (overlapCut m:ℝ)^2) :
    totalCost (overlapCut m) * (↑(m^2/a : ℕ) : ℝ) ≤ (m:ℝ) * (overlapCut m:ℝ)^2 := by
  have hf : (a:ℝ) * (↑(m^2/a : ℕ) : ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast Nat.mul_div_le (m^2) a
  apply le_of_mul_le_mul_left _ (by exact_mod_cast ha : (0:ℝ) < a)
  linarith only [mul_le_mul_of_nonneg_left hf (removalCost_nonneg (overlapCut m)),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]

/-- All discarded stretch costs together fit an explicit allowance. -/
theorem combined_tail_bound (m : ℕ) :
    totalSeparateCost m - combinedCore m ≤ 15 * (m:ℝ) * (overlapCut m:ℝ)^2 := by
  let W := totalCost (overlapCut m)
  have hw : 0 ≤ W := removalCost_nonneg _
  let U := fun q => 6 * W * combinedBudget m q
  have hu : ∀ q, 0 ≤ U q := by
    intro q
    have h := Chebyshev.theta_nonneg (↑(m^2/q : ℕ))
    unfold U combinedBudget
    positivity
  have ha : 1 ≤ 15 * overlapLevel m := by unfold overlapLevel; omega
  refine (fullBlocks_cut_bound m _ ha U hu _ (by positivity) ?_ ?_).trans (min_le_left _ _)
  · intro q hq hm
    unfold U W
    rw [← mul_sub]
    exact separateCost_budget m q hq hm
  · intro q hq h
    unfold U
    refine (mul_le_mul_of_nonneg_left (combinedBudget_bound m q)
      (show 0 ≤ 6 * W by positivity)).trans ?_
    unfold W
    linarith only [combined_cut_rows m q hq h]

/-- Square-root log-squared scale, uniformly for every integer m ≥ 2. -/
theorem combined_tail_log (m : ℕ) (hm : 2 ≤ m) :
    totalSeparateCost m - combinedCore m ≤ 3375 * (m * log (m:ℝ)^2) := by
  refine (combined_tail_bound m).trans ?_
  calc
    _ ≤ 15 * (m:ℝ) * (15 * log (m:ℝ))^2 := by
      gcongr
      exact overlapCut_bound m hm
    _ = _ := by ring

/-- A simpler sufficient cutoff uses only the binary length of K.
Every retained group satisfies a K < m (1 + floor(log₂ K)). -/
theorem combined_cut_binary (m a : ℕ)
    (h : (a:ℝ) * (overlapCut m:ℝ)^2 < (m:ℝ) * totalCost (overlapCut m)) :
    a * overlapCut m < m * (1 + Nat.log 2 (overlapCut m)) := by
  have hk : 1 ≤ overlapCut m := by unfold overlapCut overlapLevel; omega
  have h' : (a:ℝ) * overlapCut m <
      (m:ℝ) * (1 + (Nat.log 2 (overlapCut m):ℝ)) := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α := ℝ) (overlapCut m))
    linarith only [h, mul_le_mul_of_nonneg_left (totalCost_log _ hk)
      (Nat.cast_nonneg (α := ℝ) m)]
  exact_mod_cast h'

end PrimeGeometry.Layers
