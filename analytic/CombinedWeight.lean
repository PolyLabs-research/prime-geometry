module

public import StretchCriterion
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# A logarithmic bound for the cost of removing denominators

The alternating sign at a positive integer is one minus twice the
indicator of even integers. Subtracting twice the coefficient at half
the index (when integral) therefore turns the removal weights into the
Möbius function. Halving the index now gives a geometric decomposition
of their total cost.
-/

public section

namespace PrimeGeometry.Layers

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private theorem alternating_sum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, removalWeight d * (-1:ℝ)^(n/d - 1) =
      (1 : ArithmeticFunction ℝ) n := by
  obtain ⟨_, _, h⟩ := depthWeight_bound
  have h' : depthWeight n n = (1 : ArithmeticFunction ℝ) n := by
    rw [one_apply]
    by_cases he : n = 1
    · subst n
      exact (h 1 hn).1
    rw [ite_eq_right he]
    exact (h n hn).2.1 n (by omega) le_rfl
  rw [← h', depthWeight]
  simp only [dilatedSign, mul_ite, mul_zero, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  rw [Nat.mem_divisors, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨hd,_⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩,hd⟩
  · exact fun h => ⟨h.2,hn.ne'⟩

private theorem halve_divisors (n : ℕ) :
    ∑ d ∈ n.divisors with 2 ∣ d, removalWeight (d/2) =
      ∑ r ∈ n.divisors with 2 ∣ n/r, removalWeight r := by
  refine sum_bij' (fun d _ => d/2) (fun r _ => r*2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd,he⟩ := mem_filter.mp hd
    have hr := (Nat.div_dvd_of_dvd he).trans (Nat.dvd_of_mem_divisors hd)
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hr,(Nat.mem_divisors.mp hd).2⟩,
      (Nat.dvd_div_iff_mul_dvd hr).mpr ?_⟩
    rw [Nat.div_mul_cancel he]
    exact Nat.dvd_of_mem_divisors hd
  · intro r hr
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hr
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd).mp he, hn⟩,
      dvd_mul_left _ _⟩
  · exact fun d hd => Nat.div_mul_cancel (mem_filter.mp hd).2
  · exact fun r _ => Nat.mul_div_cancel r (by decide)
  · exact fun _ _ => rfl

private theorem doubling_inverse (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, (removalWeight d -
      2 * (if 2 ∣ d then removalWeight (d/2) else 0)) = (1 : ArithmeticFunction ℝ) n := by
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, halve_divisors, sum_filter, mul_sum,
    ← sum_sub_distrib, ← alternating_sum n hn]
  refine sum_congr rfl fun d hd => ?_
  have hpos := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))
    (Nat.pos_of_mem_divisors hd)
  by_cases h : 2 ∣ n/d
  · have ho : Odd (n/d-1) := Nat.odd_iff.mpr (by omega)
    rw [ite_eq_left h, ho.neg_one_pow]
    ring
  · have he : Even (n/d-1) := Nat.even_iff.mpr (by omega)
    rw [ite_eq_right h, he.neg_one_pow]
    ring

/-- The removal coefficient is the Möbius value plus twice the removal
coefficient at half the index whenever that index is integral. -/
theorem removalWeight_moebius (n : ℕ) (hn : 0 < n) :
    removalWeight n = (μ n : ℝ) + 2 * (if 2 ∣ n then removalWeight (n/2) else 0) := by
  have hμ (d : ℕ) (_ : 0 < d) :
      ∑ r ∈ d.divisors, (μ r : ℝ) = (1 : ArithmeticFunction ℝ) d := by
    rw [← coe_moebius_mul_coe_zeta, coe_mul_zeta_apply]
    simp only [intCoe_apply]
  exact sub_eq_iff_eq_add.mp
    ((sum_eq_iff_sum_mul_moebius_eq.mp doubling_inverse n hn).symm.trans
      (sum_eq_iff_sum_mul_moebius_eq.mp hμ n hn))

private theorem halve_cost (k : ℕ) :
    ∑ d ∈ Ioc 0 k with 2 ∣ d, |removalWeight (d/2)| = totalCost (k/2) := by
  unfold totalCost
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
  · exact fun _ _ => rfl

/-- Each halving step costs at most the current number of denominators
in addition to twice the cost of the smaller problem. -/
theorem totalCost_half (k : ℕ) : totalCost k ≤ k + 2 * totalCost (k/2) := by
  calc
    _ ≤ ∑ d ∈ Ioc 0 k, (1 + 2 * (if 2 ∣ d then |removalWeight (d/2)| else 0)) := by
      refine sum_le_sum fun d hd => ?_
      rw [removalWeight_moebius d (mem_Ioc.mp hd).1]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact_mod_cast (abs_moebius_le_one (n := d))
      · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        simp only [abs_ite, abs_zero]
        exact le_rfl
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter, halve_cost]
      simp

/-- The cost of all denominators up to k is bounded by k times the
number of binary digits of k. -/
theorem totalCost_log (k : ℕ) (hk : 1 ≤ k) :
    totalCost k ≤ (k:ℝ) * (1 + (Nat.log 2 k : ℝ)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    refine (totalCost_half k).trans ?_
    by_cases h : 2 ≤ k
    · have hd : 2 * (↑(k/2) : ℝ) ≤ k := by exact_mod_cast Nat.mul_div_le k 2
      rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) h, Nat.cast_add, Nat.cast_one]
      have hi := ih (k/2) (by omega) (by omega)
      linarith only [hi, mul_le_mul_of_nonneg_right hd
        (by positivity : 0 ≤ 1 + (Nat.log 2 (k/2) : ℝ))]
    · rw [Nat.log_of_lt (by omega : k < 2), show k/2 = 0 by omega]
      simp [totalCost]

end PrimeGeometry.Layers
