module

public import MixBalance

/-!
# A uniform bound on sums of the combined coefficients

Summing over consecutive quotients first cancels complete periods of
each parity difference. The remaining bound depends on the scales
and their coefficients, independently of the length of the interval.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- The sum of the bounds for each weighted parity difference. -/
noncomputable def waveBudget (m a r d e : ℕ) : ℝ :=
  (∑ q ∈ Ico a (2*a), |bandWeight m q| * ∑ i ∈ Ioc 0 r,
    |removalWeight i| * ((((q*i : ℕ) : ℝ) + ((q+1)*i : ℕ))/2)) +
  |removalWeight d * removalWeight (5 * overlapLevel m)| *
    ((((a*e : ℕ) : ℝ) + (a*d : ℕ))/2)

theorem waveBudget_nonneg (m a r d e : ℕ) : 0 ≤ waveBudget m a r d e := by
  unfold waveBudget
  positivity

/-- Every interval of consecutive quotients has the same upper bound. -/
theorem combinedWave_sum_le (m a r d e l h : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (he : d < e) :
    |∑ t ∈ Ico l h, combinedWave m a r d e t| ≤ waveBudget m a r d e := by
  unfold combinedWave waveBudget
  rw [sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold oldWave
    rw [sum_neg_distrib, abs_neg, sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
    rw [← mul_sum, abs_mul, sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [← mul_sum, abs_mul]
    have hq' := ha.trans (mem_Ico.mp hq).1
    have hi' := (mem_Ioc.mp hi).1
    exact mul_le_mul_of_nonneg_left (parityGap_sum_le _ _ _ _
      (Nat.mul_pos hq' hi') (Nat.mul_pos (Nat.succ_pos _) hi')) (abs_nonneg _)
  · unfold copyWave
    rw [← mul_sum, abs_mul]
    exact mul_le_mul_of_nonneg_left (parityGap_sum_le _ _ _ _
      (Nat.mul_pos ha (hd.trans he.le)) (Nat.mul_pos ha hd)) (abs_nonneg _)

end PrimeGeometry.Layers
