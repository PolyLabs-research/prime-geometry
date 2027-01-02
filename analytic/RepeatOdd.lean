module

public import ClassTest

/-!
# Removal weights at repeated endpoints

Fixing the power of two in a divisor leaves the divisors of the odd
part. Their Möbius values sum to zero unless the odd part is one.
-/

public section

namespace PrimeGeometry.Layers

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private theorem repeat_odd_val (t w : ℕ) (hw : Odd w) :
    padicValNat 2 (2^t * w) = t := by
  rw [padicValNat.mul (by positivity) hw.pos.ne', padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hw.coprime_two_left),
    Nat.add_zero]

private theorem repeat_odd_set (t w j : ℕ) (hw : Odd w) (hj : j ≤ t) :
    (Ioc 0 (2^t*w)).filter (fun i => i ∣ 2^t*w ∧ padicValNat 2 i = j) =
      w.divisors.image (fun d => 2^j * d) := by
  have hn : 0 < 2^t*w := Nat.mul_pos (by positivity) hw.pos
  ext i
  rw [mem_filter, mem_Ioc, mem_image]
  constructor
  · rintro ⟨⟨hi,_⟩,hdv,hv⟩
    obtain ⟨k,d,hd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hi.ne'
    rw [repeat_odd_val k d hd] at hv
    subst k
    have h : d ∣ 2^t*w := (dvd_mul_left d _).trans hdv
    have hdw : d ∣ w := (hd.coprime_two_left.symm.pow_right t).dvd_of_dvd_mul_left h
    exact ⟨d, Nat.mem_divisors.mpr ⟨hdw,hw.pos.ne'⟩,rfl⟩
  · rintro ⟨d,hd,rfl⟩
    have hdw := Nat.dvd_of_mem_divisors hd
    have hdv := Nat.mul_dvd_mul (pow_dvd_pow 2 hj) hdw
    exact ⟨⟨Nat.pos_of_dvd_of_pos hdv hn,Nat.le_of_dvd hn hdv⟩,
      hdv, repeat_odd_val j d (hw.of_dvd_nat hdw)⟩

/-- The sum of removal weights in one valuation class of the full
divisor set can survive only when the argument is a power of two. -/
theorem repeat_odd_sum (t w j : ℕ) (hw : Odd w) :
    (∑ i ∈ Ioc 0 (2^t * w), removalWeight i *
      (if i ∣ 2^t * w ∧ padicValNat 2 i = j then (1:ℝ) else 0)) =
      if j ≤ t ∧ w = 1 then (2:ℝ)^(j-1) else 0 := by
  by_cases hj : j ≤ t
  · have hμ : ∑ d ∈ w.divisors, (μ d : ℝ) = (1 : ArithmeticFunction ℝ) w := by
      rw [← coe_moebius_mul_coe_zeta, coe_mul_zeta_apply]
      simp only [intCoe_apply]
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    rw [repeat_odd_set t w j hw hj, sum_image (by
      intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^j) h)]
    calc
      _ = (2:ℝ)^(j-1) * ∑ d ∈ w.divisors, (μ d : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun d hd =>
          removalWeight_odd_part d j (hw.of_dvd_nat (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [hμ, one_apply]; simp [hj, mul_ite]
  · rw [ite_eq_right (fun h => hj h.1)]
    refine sum_eq_zero fun i _ => ?_
    rw [ite_eq_right ?_, mul_zero]
    rintro ⟨hi,hv⟩
    have hn : 2^t*w ≠ 0 := mul_ne_zero (by positivity) hw.pos.ne'
    have h : 2^j ∣ 2^t*w := by rw [← hv]; exact pow_padicValNat_dvd.trans hi
    exact hj ((padicValNat_dvd_iff_le hn).mp h |>.trans_eq (repeat_odd_val t w hw))

/-- Every complete class cancels when the odd part exceeds one. -/
theorem repeat_odd_cancel (t w j : ℕ) (hw : Odd w) (hw' : 1 < w) :
    (∑ i ∈ Ioc 0 (2^t * w), removalWeight i *
      (if i ∣ 2^t * w ∧ padicValNat 2 i = j then (1:ℝ) else 0)) = 0 := by
  rw [repeat_odd_sum t w j hw, ite_eq_right (fun h => hw'.ne h.2.symm)]

end PrimeGeometry.Layers
