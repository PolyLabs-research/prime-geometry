module

public import NestCost

/-!
# Comparing nearby chains

Subtract one reference value on each block. Its cost uses the signed
sum of the jumps, leaving only local differences to charge separately.
If the signed totals at each depth have square-root decay, the sum over
depths is a geometric series.
-/

public section

namespace PrimeGeometry.Layers

open Finset Real Filter

/-- A signed block estimate with a freely chosen reference value. -/
theorem nest_reference (s : Finset ℕ) (w y : ℕ → ℝ) (c : ℝ) :
    |∑ p ∈ s, w p * y p| ≤ |∑ p ∈ s, w p| * |c| +
      ∑ p ∈ s, |w p| * |y p - c| := by
  have h : (∑ p ∈ s, w p * y p) =
      (∑ p ∈ s, w p) * c + ∑ p ∈ s, w p * (y p - c) := by
    rw [sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  rw [h,← abs_mul]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  simpa only [abs_mul] using abs_sum_le_sum_abs (fun p => w p * (y p - c)) s

/-- One local comparison for each cell in a partition of the locations. -/
theorem nest_blocks (s : Finset ℕ) (w y : ℕ → ℝ) (cell : ℕ → ℕ) (c : ℕ → ℝ) :
    |∑ p ∈ s, w p * y p| ≤
      (∑ j ∈ s.image cell, |∑ p ∈ s.filter (fun p => cell p = j), w p| * |c j|) +
      ∑ p ∈ s, |w p| * |y p - c (cell p)| := by
  rw [← sum_fiberwise_of_maps_to (s := s) (fun _ => mem_image_of_mem cell)
        (fun p => w p * y p),
      ← sum_fiberwise_of_maps_to (s := s) (fun _ => mem_image_of_mem cell)
        (fun p => |w p| * |y p - c (cell p)|), ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  refine (nest_reference _ w y (c j)).trans (add_le_add le_rfl ?_)
  exact sum_le_sum fun p hp => by rw [(mem_filter.mp hp).2]

private theorem nest_geo (e T : ℕ) (_he : 1 ≤ e) :
    (∑ l ∈ range T, if 2^l < e then √((2:ℝ)^l) else 0) ≤ 4 * √(e:ℝ) := by
  suffices h : ∀ n : ℕ, (∑ l ∈ range n, if 2^l < e then √((2:ℝ)^l) else 0) ≤
      4 * √(↑(min e (if n = 0 then 1 else 2^(n-1))):ℝ) by
    exact (h T).trans (by gcongr; exact min_le_left _ _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    split_ifs with hn
    · rw [min_eq_right hn.le,Nat.cast_pow,Nat.cast_ofNat]
      cases n with
      | zero => norm_num
      | succ n =>
        rw [ite_eq_right (Nat.succ_ne_zero n),Nat.add_sub_cancel,
          min_eq_right ((Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (Nat.le_succ n)).trans hn.le),
          Nat.cast_pow,Nat.cast_ofNat] at ih
        rw [pow_succ, sqrt_mul (by positivity)]
        have h2 : 4 ≤ 3 * √(2:ℝ) := by
          nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg (2:ℝ)]
        linarith [mul_le_mul_of_nonneg_left h2 (sqrt_nonneg ((2:ℝ)^n))]
    · rw [add_zero,min_eq_left (le_of_not_gt hn)]
      exact ih.trans (by gcongr; exact min_le_left _ _)

/-- Under square-root decay of the signed layer totals the sum over
depths has no extra factor counting the number of layers. -/
theorem nest_geometric (e T : ℕ) (f : ℕ → ℝ) (he : 1 ≤ e)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ l ∈ range T, f l ≤ B / √((2:ℝ)^l))
    (hz : ∀ l ∈ range T, e ≤ 2^l → f l = 0) :
    (2 * ∑ l ∈ range T, (if l = 0 then (1:ℝ) else 2^l-1) * f l) ≤ 8 * B * √(e:ℝ) := by
  have hl : (∑ l ∈ range T, (if l = 0 then (1:ℝ) else 2^l-1) * f l) ≤
      B * ∑ l ∈ range T, if 2^l < e then √((2:ℝ)^l) else 0 := by
    rw [mul_sum]
    refine sum_le_sum fun l ht => ?_
    split_ifs with h₀ h₁
    · subst l
      simpa using h 0 ht
    · rw [hz l ht (by omega),mul_zero,mul_zero]
    · have hp : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
      calc
        _ ≤ (2^l-1) * (B / √((2:ℝ)^l)) :=
          mul_le_mul_of_nonneg_left (h l ht) (by linarith)
        _ ≤ 2^l * (B / √((2:ℝ)^l)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = B * √((2:ℝ)^l) := by
          rw [← mul_div_assoc, div_eq_iff (by positivity), mul_assoc, mul_self_sqrt (by positivity)]
          ring
    · rw [hz l ht (by omega),mul_zero,mul_zero]
  linarith only [hl, mul_le_mul_of_nonneg_left (nest_geo e T he) hb]

end PrimeGeometry.Layers
