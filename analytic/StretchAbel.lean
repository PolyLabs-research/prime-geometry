module

public import StretchDefs

/-!
# Summation by parts across changes of sign

Multiplying each stretch by its own factor of magnitude at most one
cannot increase any absolute step of the prefix. Inside a stretch the
factor is constant. Across a break the two absolute endpoint values
already add to the entire absolute step.
-/

public section

namespace PrimeGeometry.Layers

open Finset

/-- A separate contraction on each stretch preserves the step bound. -/
theorem run_step_bound (p s : ℕ → ℝ) (hs : ∀ i, |s i| ≤ 1) (q : ℕ) :
    |s (runIndex p (q+1)) * p (q+1) - s (runIndex p q) * p q| ≤ |p (q+1) - p q| := by
  by_cases h : 0 < p q * p (q+1)
  · rw [runIndex, ite_eq_left h, ← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hs _)
  have hp (i : ℕ) : |s (runIndex p i) * p i| ≤ |p i| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hs _)
  refine (abs_sub _ _).trans ((add_le_add (hp _) (hp _)).trans ?_)
  rcases mul_nonpos_iff.mp (le_of_not_gt h) with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [abs_of_nonpos hb, abs_of_nonneg ha, abs_of_nonpos (sub_nonpos.mpr (hb.trans ha))]
    linarith
  · rw [abs_of_nonneg hb, abs_of_nonpos ha, abs_of_nonneg (sub_nonneg.mpr (ha.trans hb))]
    linarith

/-- When both endpoint coefficients vanish we may subtract any common
reference density c from the values on the right. -/
theorem run_abel_bound (p v s : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (ha : p a = 0) (hb : p b = 0) (hs : ∀ i, |s i| ≤ 1) (c : ℝ) :
    |∑ q ∈ Ico a b, (s (runIndex p (q+1)) * p (q+1)) * (v q - v (q+1))| ≤
      ∑ q ∈ Ico a b, |p (q+1) - p q| * |v q - c| := by
  let w (i : ℕ) := s (runIndex p i) * p i
  let F (i : ℕ) := w i * (v i - c)
  have ht : ∑ q ∈ Ico a b, (F q - F (q+1)) = 0 := by
    have he : ∑ q ∈ Ico a b, (F q - F (q+1)) = F a - F b := by
      simpa only [neg_sub_neg] using sum_Ico_sub (fun i => -F i) hab
    rw [he]
    simp [F, w, ha, hb]
  have he : ∑ q ∈ Ico a b, w (q+1) * (v q - v (q+1)) =
      ∑ q ∈ Ico a b, (w (q+1) - w q) * (v q - c) := by
    rw [← add_zero (∑ q ∈ Ico a b, (w (q+1) - w q) * (v q - c)), ← ht, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    unfold F
    ring
  change |∑ q ∈ Ico a b, w (q+1) * (v q - v (q+1))| ≤ _
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (run_step_bound p s hs q) (abs_nonneg _)

end PrimeGeometry.Layers
