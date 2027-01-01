module

public import StretchCriterion

/-!
# Costs on disjoint intervals of rows

Each complete block has integer rows in (m²/(2a), m²/a]. Its weight
bound only uses the sum of absolute removal coefficients. Taking
reference density zero leaves a charge on prime logarithms alone for
the stretches of a late block. Adding the row count also covers the
early reading. Consecutive blocks then share an exact endpoint.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- A primitive for both the prime logarithms and the integer row counts. -/
noncomputable def combinedBudget (m a : ℕ) : ℝ :=
  Chebyshev.theta (↑(m^2/a : ℕ)) + (↑(m^2/a : ℕ) : ℝ)

private theorem telescope (f : ℕ → ℝ) (a : ℕ) :
    ∑ q ∈ Ico a (2*a), (f q - f (q+1)) = f a - f (2*a) := by
  simpa only [neg_sub_neg] using sum_Ico_sub (fun i => -f i) (by omega : a ≤ 2*a)

private theorem prime_nonneg (m q : ℕ) (hq : 1 ≤ q) : 0 ≤ bandPrime m q := by
  unfold bandPrime bandDiff
  apply sub_nonneg.mpr
  apply Chebyshev.theta_mono
  exact_mod_cast Nat.div_le_div_left (a := m^2) (Nat.le_succ q) hq

/-- Keep the exact removal cost rather than replacing it by a square. -/
theorem bandWeight_cost (m q : ℕ) :
    |bandWeight m q| ≤ 3 * totalCost (overlapCut m) := by
  rw [bandWeight, rowWeight_eq, totalCost, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  rw [abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact_mod_cast overlapMask_bound (q/r)

/-- The same bound holds for the average over all integer rows. -/
theorem meanWeight_cost (m a : ℕ) (ha : 1 ≤ a) (hm : 2*a ≤ m) :
    |meanWeight m a| ≤ 3 * totalCost (overlapCut m) := by
  have hl := blockLength_pos m a ha hm
  have he : ∑ q ∈ Ico a (2*a), bandLength m q = blockLength m a :=
    telescope (fun q => (↑(m^2/q : ℕ) : ℝ)) a
  rw [meanWeight, abs_div, abs_of_pos hl, div_le_iff₀ hl, ← he, mul_sum, blockDrift]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hq
  have h := bandLength_pos m q (ha.trans h₁) (h₂.trans_le hm)
  rw [abs_mul, abs_of_pos h]
  exact mul_le_mul_of_nonneg_right (bandWeight_cost m q) h.le

/-- Without pairing, the sum of all absolute stretch subtotals is
bounded by the prime logarithms in this group times a common factor. -/
theorem stretchMass_theta (m a : ℕ) (ha : 1 ≤ a) (hm : 2*a ≤ m) :
    stretchMass m a ≤ 6 * totalCost (overlapCut m) *
      (Chebyshev.theta (↑(m^2/a : ℕ)) - Chebyshev.theta (↑(m^2/(2*a) : ℕ))) := by
  have he : ∑ q ∈ Ico a (2*a), bandPrime m q =
      Chebyshev.theta (↑(m^2/a : ℕ)) - Chebyshev.theta (↑(m^2/(2*a) : ℕ)) :=
    telescope (fun q => Chebyshev.theta (↑(m^2/q : ℕ))) a
  rw [← he, mul_sum]
  refine (stretchMass_upper m a ha hm 0).trans (sum_le_sum fun q hq => ?_)
  have hp := prime_nonneg m q (ha.trans (mem_Ico.mp hq).1)
  rw [zero_mul, sub_zero, abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_right _ hp
  exact (abs_sub _ _).trans (by linarith only [bandWeight_cost m q, meanWeight_cost m a ha hm])

/-- The original block reading is covered by the prime logarithms and
the row count of exactly the same interval. -/
theorem bandTotal_budget (m a : ℕ) (ha : 1 ≤ a) (hm : 2*a ≤ m) :
    |bandTotal m a (2*a) thetaError| ≤ 3 * totalCost (overlapCut m) *
      (combinedBudget m a - combinedBudget m (2*a)) := by
  rw [← telescope (combinedBudget m) a, mul_sum, bandTotal]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hq
  have hp := prime_nonneg m q (ha.trans h₁)
  have hl := bandLength_pos m q (ha.trans h₁) (h₂.trans_le hm)
  have hd : bandDiff thetaError (m^2) q = bandPrime m q - bandLength m q := by
    unfold bandDiff thetaError bandPrime bandLength
    unfold bandDiff
    ring
  have he : combinedBudget m q - combinedBudget m (q+1) = bandPrime m q + bandLength m q := by
    unfold combinedBudget bandPrime bandLength bandDiff
    ring
  rw [abs_mul, hd, he]
  apply mul_le_mul (bandWeight_cost m q) _ (abs_nonneg _) ((abs_nonneg _).trans (bandWeight_cost m q))
  simpa only [abs_of_nonneg hp, abs_of_pos hl] using abs_sub (bandPrime m q) (bandLength m q)

/-- A common endpoint difference works on both sides of the transition. -/
theorem separateCost_budget (m a : ℕ) (ha : 1 ≤ a) (hm : 2*a ≤ m) :
    separateCost m a ≤ 6 * totalCost (overlapCut m) *
      (combinedBudget m a - combinedBudget m (2*a)) := by
  unfold separateCost
  split
  · refine (stretchMass_theta m a ha hm).trans ?_
    apply mul_le_mul_of_nonneg_left
    · unfold combinedBudget
      have hl := blockLength_pos m a ha hm
      unfold blockLength at hl
      linarith only [hl]
    · linarith only [(abs_nonneg _).trans (bandWeight_cost m a)]
  · linarith only [bandTotal_budget m a ha hm, abs_nonneg (bandTotal m a (2*a) thetaError)]

end PrimeGeometry.Layers
