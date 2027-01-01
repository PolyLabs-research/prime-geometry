module

public import OverlapMask
public import FirstDilation

/-!
# Isolating the first interval comparison

At integer row j the quotient ⌊n/j⌋ determines the entire signed weight.
Above n/6 each of the three endpoints reaches the row at most once,
so those rows give the first comparison exactly.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem endpoint_rows (f : ℕ → ℝ) (hf : f 0 = 0) (n k : ℕ) :
    alt (n/k) f = ∑ j ∈ Ioc 0 n, (↑(n/j/k % 2) : ℝ) * (f j - f (j-1)) := by
  rw [alt_rows f hf]
  calc
    _ = ∑ j ∈ Ioc 0 n, if Odd (n/k/j) then f j - f (j-1) else 0 := by
      refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self n k)) ?_
      intro j hj hj'
      have hj₀ := (mem_Ioc.mp hj).1
      have hl : n/k < j := lt_of_not_ge fun h => hj' (mem_Ioc.mpr ⟨hj₀, h⟩)
      simp [Nat.div_eq_of_lt hl]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm k j, ← Nat.div_div_eq_div_mul]
      by_cases h : Odd (n/j/k)
      · simp [h, Nat.odd_iff.mp h]
      · simp [h, Nat.not_odd_iff.mp h]

/-- Overlapping comparisons combine into a single coefficient at each row. -/
theorem alt_tilted_rows (f : ℕ → ℝ) (hf : f 0 = 0) (n : ℕ) :
    alt n (tilted f) = ∑ j ∈ Ioc 0 n, (overlapMask (n/j) : ℝ) * (f j - f (j-1)) := by
  rw [alt_tilted f hf, tilted]
  simp only [endpoint_rows f hf, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold overlapMask
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  ring

private theorem endpoint_above (f : ℕ → ℝ) (n k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 6) :
    ∑ j ∈ Ioc (n/6) n, (↑(n/j/k % 2) : ℝ) * (f j - f (j-1)) = f (n/k) - f (n/6) := by
  have hp : 0 < k := by omega
  have hle : n/6 ≤ n/k := Nat.div_le_div_left hk' hp
  calc
    _ = ∑ j ∈ Ioc (n/6) (n/k), (↑(n/j/k % 2) : ℝ) * (f j - f (j-1)) := by
      symm
      refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self n k)) ?_
      intro j hj hj'
      have h := (mem_Ioc.mp hj).1
      have hl : n/k < j := lt_of_not_ge fun he => hj' (mem_Ioc.mpr ⟨h, he⟩)
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm j k, ← Nat.div_div_eq_div_mul]
      simp [Nat.div_eq_of_lt hl]
    _ = ∑ j ∈ Ioc (n/6) (n/k), (f j - f (j-1)) := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
      have hj₀ : 0 < j := by omega
      have h₃ : n/j < 6 := by
        rw [Nat.div_lt_iff_lt_mul hj₀, Nat.mul_comm]
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mp h₁
      have h₄ : k ≤ n/j := by
        rw [Nat.le_div_iff_mul_le hj₀, Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hp).mp h₂
      have h₅ : n/j/k = 1 := by
        have ha : n/j/k < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
        have hb := Nat.div_pos h₄ hp
        omega
      simp [h₅]
    _ = _ := by
      generalize n/k = m at hle ⊢
      induction m, hle using Nat.le_induction with
      | base => simp
      | succ m h ih =>
        rw [sum_Ioc_succ_top h, ih, Nat.add_sub_cancel]
        ring

/-- The first comparison and the smaller intervals use disjoint rows.
Only rows at or below n/6 remain after removing the first comparison. -/
theorem alt_tilted_split (f : ℕ → ℝ) (hf : f 0 = 0) (n : ℕ) :
    alt n (tilted f) = tilted f n +
      ∑ j ∈ Ioc 0 (n/6), (overlapMask (n/j) : ℝ) * (f j - f (j-1)) := by
  rw [alt_tilted_rows f hf, ← sum_Ioc_consecutive _ (Nat.zero_le (n/6)) (Nat.div_le_self n 6),
    add_comm]
  congr 1
  unfold overlapMask tilted
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
  rw [endpoint_above f n 4 (by decide) (by decide), endpoint_above f n 5 (by decide) (by decide),
    endpoint_above f n 3 (by decide) (by decide)]
  ring

end PrimeGeometry.Layers
