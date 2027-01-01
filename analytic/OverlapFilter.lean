module

public import OverlapRows
public import OverlapDeep

/-!
# Keeping only rows that occur in multiple smaller comparisons

Combine the alternating totals at n, ⌊n/2⌋ and ⌊n/3⌋ with signs +,+,−.
The first comparison is unchanged. In the remainder every row belongs
to at least two of the original smaller intervals.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real

/-- Quotients from 12 on are covered by at least two distinct
smaller copies. The admissible indices satisfy q/5 < d ≤ q/3. -/
theorem overlap_coverage (q : ℕ) (hq : 12 ≤ q) :
    2 ≤ (Ioc (q/5) (q/3)).card ∧ ∀ d ∈ Ioc (q/5) (q/3), 2 ≤ d := by
  rw [Nat.card_Ioc]
  simp only [mem_Ioc]
  constructor
  · omega
  · intro d hd
    omega

private theorem scaled_rows (f : ℕ → ℝ) (hf : f 0 = 0) (n k : ℕ)
    (hk : 2 ≤ k) (hk' : k ≤ 6) :
    alt (n/k) (tilted f) =
      ∑ j ∈ Ioc 0 (n/6), (overlapMask (n/j/k) : ℝ) * (f j - f (j-1)) := by
  have hp : 0 < k := by omega
  rw [alt_tilted_rows f hf]
  have he (j : ℕ) : n/k/j = n/j/k := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm k j, ← Nat.div_div_eq_div_mul]
  simp only [he]
  symm
  refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_div_left hk' hp)) ?_
  intro j hj hj'
  have hj₀ := (mem_Ioc.mp hj).1
  have hl : n/6 < j := lt_of_not_ge fun h => hj' (mem_Ioc.mpr ⟨hj₀, h⟩)
  have hs : n/j < 6 := by
    rw [Nat.div_lt_iff_lt_mul hj₀, Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mp hl
  have lt : n/j/k < 3 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have hz : overlapMask (n/j/k) = 0 := by
    generalize n/j/k = q at lt ⊢
    interval_cases q <;> decide
  rw [hz, Int.cast_zero, zero_mul]

/-- All the weighted rows below the first comparison that survive
the three-height combination. -/
noncomputable def overlapTail (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 (n/12), (deepMask (n/j) : ℝ) * (f j - f (j-1))

/-- Exact extraction for every sequence vanishing at zero. -/
theorem overlap_isolation (f : ℕ → ℝ) (hf : f 0 = 0) (n : ℕ) :
    alt n (tilted f) + alt (n/2) (tilted f) - alt (n/3) (tilted f) =
      tilted f n + overlapTail f n := by
  rw [alt_tilted_split f hf n, scaled_rows f hf n 2 (by decide) (by decide),
    scaled_rows f hf n 3 (by decide) (by decide), add_assoc, add_sub_assoc,
    ← sum_add_distrib, ← sum_sub_distrib]
  congr 1
  unfold overlapTail
  simp only [deepMask, Int.cast_sub, Int.cast_add, sub_mul, add_mul]
  symm
  refine sum_subset (Ioc_subset_Ioc_right (by omega : n/12 ≤ n/6)) ?_
  intro j hj hj'
  obtain ⟨hp,hu⟩ := mem_Ioc.mp hj
  have hl : n/12 < j := lt_of_not_ge fun h => hj' (mem_Ioc.mpr ⟨hp, h⟩)
  have ha : 6 ≤ n/j := by
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mp hu
  have hb : n/j < 12 := by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 12)).mp hl
  rw [← add_mul, ← sub_mul, ← Int.cast_add, ← Int.cast_sub, ← deepMask,
    deepMask_gap _ ha hb, Int.cast_zero, zero_mul]

/-- The first weighted comparison is determined up to square-root error
by the negative of the sum over overlapping rows. -/
theorem overlap_cancellation : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    |tilted thetaError n + overlapTail thetaError n| ≤ C * (√(n:ℝ) + 1) := by
  obtain ⟨C,hC,h⟩ := first_theta_cancellation
  have hz : thetaError 0 = 0 := by simp [thetaError, Chebyshev.theta_zero]
  refine ⟨3*C, by positivity, fun n => ?_⟩
  have hb (k : ℕ) (hk : k ≤ n) :
      |alt k (tilted thetaError)| ≤ C * (√(n:ℝ) + 1) := (h k).2.trans (by gcongr)
  rw [← overlap_isolation thetaError hz, abs_le]
  constructor <;> linarith only [abs_le.mp (h n).2,
    abs_le.mp (hb _ (Nat.div_le_self n 2)), abs_le.mp (hb _ (Nat.div_le_self n 3))]

end PrimeGeometry.Layers
