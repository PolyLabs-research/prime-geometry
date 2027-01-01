module

public import StretchDefs

/-!
# The sum of absolute run totals as a signed comparison

A multiplier of absolute value at most one may be chosen separately
for each run. No such choice exceeds the sum of absolute run totals.
Choosing the signs of the totals attains that sum exactly.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem index_bound (p : ℕ → ℝ) (t : ℕ) : runIndex p t ≤ t := by
  induction t with
  | zero => simp [runIndex]
  | succ t ih =>
    rw [runIndex]
    split <;> omega

/-- Each comparison contributes to just one of the indexed totals. -/
theorem runValue_weighted (p v : ℕ → ℝ) (a b : ℕ) (s : ℕ → ℝ) :
    ∑ i ∈ range (b+1), s i * runValue p v a b i =
      ∑ q ∈ Ico a b, (s (runIndex p (q+1)) * p (q+1)) * (v q - v (q+1)) := by
  simp only [runValue, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  have hq' := (mem_Ico.mp hq).2
  have hi : runIndex p (q+1) ∈ range (b+1) :=
    mem_range.mpr (by have := index_bound p (q+1); omega)
  rw [sum_eq_single_of_mem _ hi]
  · rw [ite_eq_left rfl, mul_assoc]
  · intro i _ hne
    rw [ite_eq_right (Ne.symm hne), mul_zero]

/-- No choice of bounded multipliers on the runs can exceed their mass. -/
theorem runMass_weighted (p v : ℕ → ℝ) (a b : ℕ) (s : ℕ → ℝ)
    (hs : ∀ i, |s i| ≤ 1) :
    |∑ q ∈ Ico a b, (s (runIndex p (q+1)) * p (q+1)) * (v q - v (q+1))| ≤
      runMass p v a b := by
  rw [← runValue_weighted, runMass]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hs i)

/-- The signed comparison is bounded by the sum of the absolute run totals. -/
theorem runMass_lower (p v : ℕ → ℝ) (a b : ℕ) :
    |∑ q ∈ Ico a b, p (q+1) * (v q - v (q+1))| ≤ runMass p v a b := by
  simpa only [one_mul] using runMass_weighted p v a b (fun _ => 1) (by simp)

/-- Choosing one sign per run attains the absolute mass. -/
theorem runMass_dual (p v : ℕ → ℝ) (a b : ℕ) :
    ∃ s : ℕ → ℝ, (∀ i, |s i| ≤ 1) ∧ runMass p v a b =
      ∑ q ∈ Ico a b, (s (runIndex p (q+1)) * p (q+1)) * (v q - v (q+1)) := by
  let s (i : ℕ) : ℝ := if 0 ≤ runValue p v a b i then 1 else -1
  refine ⟨s, ?_, ?_⟩
  · intro i
    unfold s
    split <;> simp
  · rw [← runValue_weighted p v a b s, runMass]
    refine sum_congr rfl fun i _ => ?_
    unfold s
    split
    · rename_i h
      rw [abs_of_nonneg h, one_mul]
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]

end PrimeGeometry.Layers
