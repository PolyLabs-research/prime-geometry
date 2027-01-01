module

public import ShiftCost
public import ShiftDefs
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The total mass of the surviving coefficients

A removal coefficient at r enters at most floor(n/r) times. Counting
these incidences before taking the absolute sum costs one harmonic
weight per r, with no further loss depending on n.
-/

public section

namespace PrimeGeometry.Layers

open Finset Real

theorem removalHarm_nonneg (k : ℕ) : 0 ≤ removalHarm k :=
  sum_nonneg fun _ _ => by positivity

private theorem multiples (r n : ℕ) :
    ((Ioc 0 n).filter fun d => r ∣ d).card = n/r := by
  rw [← Nat.card_multiples']
  congr 1
  ext d
  simp only [mem_filter, mem_Ioc, mem_range]
  omega

theorem depthWeight_mass (k n : ℕ) :
    (∑ d ∈ Ioc 0 n, |depthWeight k d|) ≤ (n:ℝ) * removalHarm k := by
  unfold depthWeight
  refine (sum_le_sum fun d _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm, removalHarm, mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (mem_Ioc.mp hr).1
  have he : (∑ d ∈ Ioc 0 n, |removalWeight r * dilatedSign r d|) =
      (↑(n/r) : ℝ) * |removalWeight r| := by
    simp only [dilatedSign, mul_ite, mul_zero, abs_ite, abs_zero, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, mul_one, ← sum_filter, sum_const, nsmul_eq_mul,
      multiples]
  rw [he, ← mul_div_assoc, le_div_iff₀ hr']
  have h : (↑(n/r) : ℝ) * r ≤ n := by exact_mod_cast Nat.div_mul_le_self n r
  linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg (removalWeight r))]

theorem depthWeight_mass_log (k n : ℕ) (hk : 1 ≤ k) :
    (∑ d ∈ Ioc 0 n, |depthWeight k d|) ≤ (n:ℝ) * (3 * (1 + log (k:ℝ))^2) :=
  (depthWeight_mass k n).trans (mul_le_mul_of_nonneg_left (removalHarm_log k hk) (by positivity))

end PrimeGeometry.Layers
