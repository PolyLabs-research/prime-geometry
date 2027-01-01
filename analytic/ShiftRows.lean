module

public import ShiftLimit

/-!
# Collecting the shifted sum by row

At row j the original quotient is t = ⌊m²/j⌋. Dividing the height
by d changes this quotient to ⌊t/d⌋. This lets us combine all the
dilations before applying the prime error increment at j.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- The total signed coefficient at a row with original quotient t. -/
noncomputable def shiftWeight (m a r t : ℕ) : ℝ :=
  -∑ d ∈ Ioc r (m^2), depthWeight r d *
    (if t/d ∈ Ico a (2*a) then bandWeight m (t/d) else 0)

/-- Extend a single group by zero so that all dilations use the same row range. -/
private theorem frozenBand_rows (m a n : ℕ) (ha : 1 ≤ a) (hn : n ≤ m^2) (f : ℕ → ℝ) :
    frozenBand m a f n = ∑ j ∈ Ioc 0 (m^2),
      (if n/j ∈ Ico a (2*a) then bandWeight m (n/j) else 0) * (f j - f (j-1)) := by
  have hset : (Ioc 0 (m^2)).filter (fun j => n/j ∈ Ico a (2*a)) =
      Ioc (n/(2*a)) (n/a) := by
    ext j
    by_cases hj : 0 < j
    · have hlo : a ≤ n/j ↔ j ≤ n/a := by
        rw [Nat.le_div_iff_mul_le hj, Nat.le_div_iff_mul_le ha, Nat.mul_comm]
      have hhi : n/j < 2*a ↔ n/(2*a) < j := by
        rw [Nat.div_lt_iff_lt_mul hj, Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]
      have := (Nat.div_le_self n a).trans hn
      simp only [mem_filter, mem_Ioc, mem_Ico, hlo, hhi]
      omega
    · simp [show j = 0 by omega]
  simp only [ite_mul, zero_mul, ← sum_filter, hset]
  exact (rows_to_bands (bandWeight m) f n a (2*a) ha (by omega)).symm

/-- All contributions from repeated uses of a row are collected in one weight. -/
theorem shiftedBand_rows (m a r : ℕ) (ha : 1 ≤ a) :
    shiftedBand m a r thetaError = ∑ j ∈ Ioc 0 (m^2),
      shiftWeight m a r (m^2/j) * (thetaError j - thetaError (j-1)) := by
  have hdiv (d j : ℕ) : m^2/d/j = m^2/j/d := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm d j]
  unfold shiftedBand shiftWeight
  simp only [frozenBand_rows m a _ ha (Nat.div_le_self _ _), mul_sum,
    neg_mul, sum_mul, mul_assoc, ← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun d _ => ?_
  rw [hdiv d j]

end PrimeGeometry.Layers
