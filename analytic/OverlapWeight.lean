module

public import OverlapExpansion
public import OverlapDepth

/-!
# Row weights after removing the first smaller comparisons

A function whose only jump is at one reads off a single row weight.
This identifies that weight with a sum of copies of the periodic
overlap mask. Its bound then depends only on the depth.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private noncomputable def unitStep (n : ℕ) : ℝ := if n = 0 then 0 else 1

private theorem unitStep_zero : unitStep 0 = 0 := by simp [unitStep]

private theorem read_weight (w : ℕ → ℝ) (hw : w 0 = 0) (q : ℕ) :
    ∑ j ∈ Ioc 0 q, w (q/j) * (unitStep j - unitStep (j-1)) = w q := by
  by_cases hq : q = 0
  · simp [hq, hw]
  rw [sum_eq_single_of_mem 1 (mem_Ioc.mpr ⟨by decide, by omega⟩)]
  · simp [unitStep]
  · intro j hj hj₁
    have hj₀ := (mem_Ioc.mp hj).1
    simp [unitStep, hj₀.ne', show j-1 ≠ 0 by omega]

/-- Each removal contributes a scaled copy of the same periodic mask. -/
theorem rowWeight_eq (k q : ℕ) :
    rowWeight (depthWeight k) q =
      ∑ r ∈ Ioc 0 k, removalWeight r * (overlapMask (q/r) : ℝ) := by
  have h₀ : rowWeight (depthWeight k) 0 = 0 := by simp [rowWeight]
  have hm : (overlapMask 0 : ℝ) = 0 := by rw [show overlapMask 0 = 0 by rfl, Int.cast_zero]
  rw [← read_weight _ h₀ q, ← weighted_rows _ unitStep unitStep_zero]
  unfold depthWeight
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [← mul_sum, alt_at_multiple _ _ _ (mem_Ioc.mp hr).1,
    alt_tilted_rows _ unitStep_zero, read_weight (fun q => (overlapMask q : ℝ)) hm]

/-- The bound is uniform in the quotient, even when many scales overlap. -/
theorem rowWeight_bound (k q : ℕ) (hk : 1 ≤ k) :
    |rowWeight (depthWeight k) q| ≤ 3 * (k:ℝ)^2 := by
  rw [rowWeight_eq]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (totalCost_le k hk) (by norm_num : (0:ℝ) ≤ 3)))
  rw [totalCost, mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact_mod_cast overlapMask_bound (q/r)

end PrimeGeometry.Layers
