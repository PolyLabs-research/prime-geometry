module

public import AlternatingFloor

/-!
# Which increments survive alternating quotient sampling?

Write each sample as a sum of first differences. The increment at j
occurs for the first ⌊n/j⌋ denominators. Alternating their signs cancels
it precisely when that count is even.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

private theorem sum_increments (f : ℕ → ℝ) (hf : f 0 = 0) (n : ℕ) :
    ∑ j ∈ Ioc 0 n, (f j - f (j-1)) = f n := by
  induction n with
  | zero => simp [hf]
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.add_sub_cancel]
    ring

/-- A common upper limit lets us compare the full and even denominator sums. -/
private theorem sum_quotient_rows (f : ℕ → ℝ) (hf : f 0 = 0) {m n : ℕ} (h : m ≤ n) :
    ∑ d ∈ Ioc 0 m, f (m / d) = ∑ j ∈ Ioc 0 n, ↑(m / j : ℕ) * (f j - f (j-1)) := by
  calc
    _ = ∑ d ∈ Ioc 0 m, ∑ j ∈ Ioc 0 n, if j * d ≤ m then f j - f (j-1) else 0 := by
      refine sum_congr rfl fun d hd => ?_
      have hd' := (mem_Ioc.mp hd).1
      have hset : (Ioc 0 n).filter (fun j => j * d ≤ m) = Ioc 0 (m / d) := by
        ext j
        simp only [mem_filter, mem_Ioc, ← Nat.le_div_iff_mul_le hd']
        have := (Nat.div_le_self m d).trans h
        omega
      rw [← sum_filter, hset, sum_increments f hf]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      have hj' := (mem_Ioc.mp hj).1
      have hset : (Ioc 0 m).filter (fun d => j * d ≤ m) = Ioc 0 (m / j) := by
        ext d
        simp only [mem_filter, mem_Ioc, Nat.mul_comm j d, ← Nat.le_div_iff_mul_le hj']
        have := Nat.div_le_self m j
        omega
      rw [← sum_filter, hset, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]

/-- The alternating sum keeps exactly the increments at odd quotients. -/
theorem alt_rows (f : ℕ → ℝ) (hf : f 0 = 0) (n : ℕ) :
    alt n f = ∑ j ∈ Ioc 0 n, if Odd (n / j) then f j - f (j-1) else 0 := by
  rw [alt, sum_quotient_rows f hf (le_refl n), sum_quotient_rows f hf (Nat.div_le_self n 2),
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 j, ← Nat.div_div_eq_div_mul,
    ← mul_assoc, ← sub_mul]
  by_cases h : Odd (n / j)
  · have hq : (↑(n / j : ℕ) : ℝ) = 2 * ↑(n / j / 2 : ℕ) + 1 := by
      rw [Nat.odd_iff] at h
      exact_mod_cast (show n / j = 2 * (n / j / 2) + 1 by omega)
    rw [ite_eq_left h, hq, add_sub_cancel_left, one_mul]
  · have hq : (↑(n / j : ℕ) : ℝ) = 2 * ↑(n / j / 2 : ℕ) := by
      rw [Nat.not_odd_iff] at h
      exact_mod_cast (show n / j = 2 * (n / j / 2) by omega)
    rw [ite_eq_right h, hq, sub_self, zero_mul]

/-- Adding the discarded increments recovers the original endpoint. -/
theorem alt_rows_complement (f : ℕ → ℝ) (hf : f 0 = 0) (n : ℕ) :
    f n = alt n f + ∑ j ∈ Ioc 0 n, if Even (n / j) then f j - f (j-1) else 0 := by
  rw [alt_rows f hf, ← sum_add_distrib]
  refine (sum_increments f hf n).symm.trans (sum_congr rfl fun j _ => ?_)
  by_cases h : Odd (n / j)
  · rw [ite_eq_left h, ite_eq_right (Nat.not_even_iff_odd.mpr h), add_zero]
  · rw [ite_eq_right h, ite_eq_left (Nat.not_odd_iff_even.mp h), zero_add]

end PrimeGeometry.Layers
