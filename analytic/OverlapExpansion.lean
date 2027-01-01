module

public import OverlapRows
public import OverlapDepth

/-!
# Row expansion with arbitrary dilation weights

For a row j put q = ⌊n/j⌋. A comparison at denominator d uses j
exactly when 3d ≤ q < 5d. Its coefficient changes from −1 to 2 at 4d.
Summing those coefficients works for any weights, including depthWeight.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- The signed coefficient of a row with quotient q. -/
noncomputable def rowWeight (b : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ d ∈ Ioc (q/5) (q/3), b d * (if 4*d ≤ q then 2 else -1)

private theorem rowWeight_prefix (b : ℕ → ℝ) (q : ℕ) :
    rowWeight b q = 3 * (∑ d ∈ Ioc 0 (q/4), b d) -
      2 * (∑ d ∈ Ioc 0 (q/5), b d) - ∑ d ∈ Ioc 0 (q/3), b d := by
  have h₁ : q/5 ≤ q/4 := by omega
  have h₂ : q/4 ≤ q/3 := by omega
  have hlo : ∑ d ∈ Ioc (q/5) (q/4), b d * (if 4*d ≤ q then 2 else -1) =
      (∑ d ∈ Ioc (q/5) (q/4), b d) * 2 := by
    rw [sum_mul]
    refine sum_congr rfl fun d hd => ?_
    have := (mem_Ioc.mp hd).2
    rw [ite_eq_left (by omega : 4*d ≤ q)]
  have hhi : ∑ d ∈ Ioc (q/4) (q/3), b d * (if 4*d ≤ q then 2 else -1) =
      (∑ d ∈ Ioc (q/4) (q/3), b d) * (-1) := by
    rw [sum_mul]
    refine sum_congr rfl fun d hd => ?_
    have := (mem_Ioc.mp hd).1
    rw [ite_eq_right (by omega : ¬4*d ≤ q)]
  rw [rowWeight, ← sum_Ioc_consecutive _ h₁ h₂, hlo, hhi,
    ← sum_Ioc_consecutive b (Nat.zero_le _) h₂, ← sum_Ioc_consecutive b (Nat.zero_le _) h₁]
  ring

private theorem prefix_increments (f : ℕ → ℝ) (hf : f 0 = 0) (n : ℕ) :
    ∑ j ∈ Ioc 0 n, (f j - f (j-1)) = f n := by
  induction n with
  | zero => simp [hf]
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.add_sub_cancel]
    ring

private theorem weighted_endpoint (b f : ℕ → ℝ) (hf : f 0 = 0) (n k : ℕ) (hk : 0 < k) :
    ∑ d ∈ Ioc 0 n, b d * f (n/d/k) =
      ∑ j ∈ Ioc 0 n, (∑ d ∈ Ioc 0 (n/j/k), b d) * (f j - f (j-1)) := by
  calc
    _ = ∑ d ∈ Ioc 0 n, ∑ j ∈ Ioc 0 n,
        if d ≤ n/j/k then b d * (f j - f (j-1)) else 0 := by
      refine sum_congr rfl fun d hd => ?_
      have hd₀ := (mem_Ioc.mp hd).1
      have hset : (Ioc 0 n).filter (fun j => d ≤ n/j/k) = Ioc 0 (n/d/k) := by
        ext j
        by_cases hj : 0 < j
        · have hn := (Nat.div_le_self (n/d) k).trans (Nat.div_le_self n d)
          have he : d ≤ n/j/k ↔ j ≤ n/d/k := by
            rw [Nat.le_div_iff_mul_le hk, Nat.le_div_iff_mul_le hj,
              Nat.le_div_iff_mul_le hk, Nat.le_div_iff_mul_le hd₀]
            rw [mul_right_comm d, mul_comm d j, mul_right_comm j]
          simp only [mem_filter, mem_Ioc, he]
          omega
        · simp [hj]
      rw [← sum_filter, hset, ← mul_sum, prefix_increments f hf]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      have hset : (Ioc 0 n).filter (fun d => d ≤ n/j/k) = Ioc 0 (n/j/k) := by
        ext d
        simp only [mem_filter, mem_Ioc]
        have := (Nat.div_le_self (n/j) k).trans (Nat.div_le_self n j)
        omega
      rw [← sum_filter, hset, sum_mul]

private theorem range_to_Ioc (g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, g (i+1) = ∑ d ∈ Ioc 0 n, g d := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_Ioc_succ_top (Nat.zero_le n), ih]

/-- The weighted sum of comparisons is exactly a sum over distinct rows. -/
theorem weighted_rows (b : ℕ → ℝ) (f : ℕ → ℝ) (hf : f 0 = 0) (n : ℕ) :
    (∑ i ∈ range n, b (i+1) * tilted f (n/(i+1))) =
      ∑ j ∈ Ioc 0 n, rowWeight b (n/j) * (f j - f (j-1)) := by
  rw [range_to_Ioc (fun d => b d * tilted f (n/d))]
  calc
    _ = 3 * (∑ d ∈ Ioc 0 n, b d * f (n/d/4)) -
        2 * (∑ d ∈ Ioc 0 n, b d * f (n/d/5)) - ∑ d ∈ Ioc 0 n, b d * f (n/d/3) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun d _ => ?_
      unfold tilted
      ring
    _ = _ := by
      rw [weighted_endpoint b f hf n 4 (by decide), weighted_endpoint b f hf n 5 (by decide),
        weighted_endpoint b f hf n 3 (by decide), mul_sum, mul_sum,
        ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [rowWeight_prefix]
      ring

end PrimeGeometry.Layers
