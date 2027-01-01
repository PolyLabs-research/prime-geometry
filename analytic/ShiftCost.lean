module

public import CombinedBarrier
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reciprocal sums of removal coefficients

In the recurrence for the removal weights the factor two at even
indices cancels against the denominator. One halving step thus costs
at most an ordinary harmonic sum.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius

/-- The cost when each weight is discounted by its index. -/
noncomputable def removalHarm (k : ℕ) : ℝ :=
  ∑ r ∈ Ioc 0 k, |removalWeight r| / (r:ℝ)

private theorem even_removalHarm (k : ℕ) :
    ∑ d ∈ Ioc 0 k with 2 ∣ d, 2 * |removalWeight (d/2)| / (d:ℝ) =
      removalHarm (k/2) := by
  unfold removalHarm
  refine sum_bij' (fun d _ => d/2) (fun r _ => r*2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd,he⟩ := mem_filter.mp hd
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro r hr
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, dvd_mul_left _ _⟩
  · exact fun d hd => Nat.div_mul_cancel (mem_filter.mp hd).2
  · exact fun r _ => Nat.mul_div_cancel r (by decide)
  · intro d hd
    have he : (d:ℝ) = 2 * (↑(d/2) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (mem_filter.mp hd).2).symm
    rw [he, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

/-- Only the even indices carry forward a cost from the previous level. -/
theorem removalHarm_half (k : ℕ) :
    removalHarm k ≤ 1 + log (k:ℝ) + removalHarm (k/2) := by
  calc
    _ ≤ ∑ d ∈ Ioc 0 k, ((d:ℝ)⁻¹ +
        if 2 ∣ d then 2 * |removalWeight (d/2)| / (d:ℝ) else 0) := by
      refine sum_le_sum fun d hd => ?_
      have h : |removalWeight d| ≤ 1 + 2 * (if 2 ∣ d then |removalWeight (d/2)| else 0) := by
        rw [removalWeight_moebius d (mem_Ioc.mp hd).1]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · exact_mod_cast (abs_moebius_le_one (n := d))
        · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          simp only [abs_ite, abs_zero]
          exact le_rfl
      refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg d)).trans_eq ?_
      rw [add_div, one_div]
      split <;> simp
    _ = (harmonic k : ℝ) + removalHarm (k/2) := by
      rw [sum_add_distrib, ← sum_filter, even_removalHarm, harmonic_eq_sum_Icc,
        show Ioc 0 k = Icc 1 k by ext; simp; omega]
      push_cast
      rfl
    _ ≤ _ := add_le_add (harmonic_le_one_add_log k) le_rfl

/-- Each halving removes at least half a unit of natural logarithm. -/
theorem removalHarm_log (k : ℕ) (hk : 1 ≤ k) :
    removalHarm k ≤ 3 * (1 + log (k:ℝ))^2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    refine (removalHarm_half k).trans ?_
    by_cases h : 2 ≤ k
    · have hdiv : 0 < (↑(k/2) : ℝ) := by exact_mod_cast show 0 < k/2 by omega
      have hd : 2 * (↑(k/2) : ℝ) ≤ k := by exact_mod_cast Nat.mul_div_le k 2
      have hlog := log_le_log (by positivity) hd
      rw [log_mul (by norm_num) hdiv.ne'] at hlog
      have hstep : 1/2 ≤ log (k:ℝ) - log (↑(k/2) : ℝ) := by
        linarith only [log_two_gt_d9, hlog]
      have hhalf := log_natCast_nonneg (k/2)
      have hi := ih (k/2) (by omega) (by omega)
      have hh := mul_le_mul_of_nonneg_right hstep
        (show 0 ≤ 2 + log (k:ℝ) + log (↑(k/2) : ℝ) by
          linarith only [hhalf, log_natCast_nonneg k])
      linarith only [hi, hh, hhalf, log_natCast_nonneg k]
    · rw [show k = 1 by omega]
      norm_num [removalHarm]

/-- A square-root discount loses at most the square root of the cutoff
relative to the reciprocal sum. -/
theorem removalRoot_le (k : ℕ) :
    (∑ r ∈ Ioc 0 k, |removalWeight r| / √(r:ℝ)) ≤ √(k:ℝ) * removalHarm k := by
  rw [removalHarm, mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
  calc
    _ = √(r:ℝ) * (|removalWeight r| / (r:ℝ)) := by
      have hr' : 0 < (r:ℝ) := by exact_mod_cast hl
      field_simp
      rw [sq_sqrt hr'.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sqrt_le_sqrt (by exact_mod_cast hu)) (by positivity)

end PrimeGeometry.Layers
