module

public import RepeatCost

/-!
# Alternating class signs detect a large part of a doubling sequence

For an interior band location p and t ≥ 1 the final term has positive
sign and all lower classes have negative sign before the dual test.
The alternating test retains at least a quarter of the total weight.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem repeat_geometric (n : ℕ) :
    3 * (∑ i ∈ range (n+1), (-1:ℝ)^i * 2^(i-1)) = 2 + (-1:ℝ)^n * 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,add_tsub_cancel_right,pow_succ,pow_succ]
    linarith

/-- The exact value of the alternating test, starting at class h. -/
theorem repeat_alternating (h n : ℕ) :
    (∑ i ∈ range (n+2), (-1:ℝ)^(h+i) *
      ((if i = n+1 then (1:ℝ) else -1) * 2^(i-1))) =
      (-1:ℝ)^h * (((-1:ℝ)^(n+1) * 2^(n+2) - 2) / 3) := by
  have hsum : (∑ i ∈ range (n+1), (-1:ℝ)^(h+i) *
      ((if i = n+1 then (1:ℝ) else -1) * 2^(i-1))) =
      -((-1:ℝ)^h * ∑ i ∈ range (n+1), (-1:ℝ)^i * 2^(i-1)) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [ite_eq_right (mem_range.mp hi).ne, pow_add]
    ring
  rw [sum_range_succ,hsum,ite_eq_left rfl,add_tsub_cancel_right,pow_add,
    pow_succ,show (2:ℝ)^(n+2) = 2^n*4 by rw [pow_add]; norm_num]
  linear_combination -((-1:ℝ)^h)/3 * repeat_geometric n

theorem repeat_witness (p n : ℕ) (hp : 1 ≤ p) :
    (2:ℝ)^n ≤ |∑ i ∈ range (n+2), (-1:ℝ)^(padicValNat 2 p+i) *
      repeatDyadic p (p*2^(n+1)) (padicValNat 2 p+i)| := by
  have hx : ∀ i ∈ range (n+2),
      repeatDyadic p (p*2^(n+1)) (padicValNat 2 p+i) =
      (if i = n+1 then (1:ℝ) else -1) * 2^(i-1) := by
    intro i hi
    have hi' := mem_range.mp hi
    simp [repeatDyadic, Nat.mul_div_cancel_left _ hp, show i ≤ n+1 by omega]
  rw [sum_congr rfl (fun i hi => congrArg ((-1:ℝ)^(padicValNat 2 p+i) * ·) (hx i hi)),
    repeat_alternating, abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  by_cases hz : n = 0
  · subst n
    norm_num
  have h2 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ n)
  have h := abs_sub_abs_le_abs_sub ((-1:ℝ)^(n+1) * 2^(n+2)) 2
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos (by positivity),
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3),le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
  refine le_trans ?_ h
  rw [pow_add]
  linarith

end PrimeGeometry.Layers
