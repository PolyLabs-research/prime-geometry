module

public import StretchCriterion

/-!
# Cutting the sum of unpaired costs at a moving group boundary

Let W be the sum of absolute removal weights through K. Keep the
group at a if a K² < m W. Since a doubles at each step, the other
groups form a final segment.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

theorem removalCost_nonneg (k : ℕ) : 0 ≤ totalCost k :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem blockReading_le_separateCost (m a : ℕ) :
    |blockReading m a| ≤ separateCost m a := by
  unfold blockReading separateCost
  split
  · exact stretchMass_lower m a
  · exact le_rfl

theorem separateCost_nonneg (m a : ℕ) : 0 ≤ separateCost m a :=
  (abs_nonneg _).trans (blockReading_le_separateCost m a)

noncomputable def coreReading (m : ℕ) (f : ℕ → ℝ) (a : ℕ) : ℝ :=
  if (a:ℝ) * (overlapCut m : ℝ)^2 < (m:ℝ) * totalCost (overlapCut m) then f a else 0

noncomputable def combinedCore (m : ℕ) : ℝ :=
  fullBlocks m (coreReading m (separateCost m)) (15 * overlapLevel m)

noncomputable def signedCore (m : ℕ) : ℝ :=
  fullBlocks m (coreReading m (blockReading m)) (15 * overlapLevel m)

/-- A dominated signed sum has the same domination on any discarded suffix. -/
theorem fullBlocks_omission (m a : ℕ) (f : ℕ → ℝ)
    (h : ∀ q, |f q| ≤ separateCost m q) :
    |fullBlocks m f a - fullBlocks m (coreReading m f) a| ≤
      fullBlocks m (separateCost m) a -
        fullBlocks m (coreReading m (separateCost m)) a := by
  conv_lhs => arg 1; lhs; rw [fullBlocks]
  conv_lhs => arg 1; rhs; rw [fullBlocks]
  conv_rhs => lhs; rw [fullBlocks]
  conv_rhs => rhs; rw [fullBlocks]
  split
  · rw [add_sub_add_comm, add_sub_add_comm (separateCost m a)]
    refine (abs_add_le _ _).trans (add_le_add ?_ (fullBlocks_omission m (2*a) f h))
    unfold coreReading
    split
    · simp
    · simpa using h a
  · simp
termination_by m-a
decreasing_by omega

theorem signedCore_error_le_omission (m : ℕ) :
    |neighbourTest m - signedCore m| ≤ totalSeparateCost m - combinedCore m :=
  fullBlocks_omission m _ _ (blockReading_le_separateCost m)

theorem combinedCore_le_totalSeparateCost (m : ℕ) :
    combinedCore m ≤ totalSeparateCost m :=
  sub_nonneg.mp ((abs_nonneg _).trans (signedCore_error_le_omission m))

/-- Telescope any upper bound of the form U(q) - U(2q) over the omitted
groups. Only the first omitted value of U has to satisfy the cap. -/
theorem fullBlocks_cut_bound (m a : ℕ) (ha : 1 ≤ a) (U : ℕ → ℝ)
    (hu : ∀ q, 0 ≤ U q) (B : ℝ) (hB : 0 ≤ B)
    (hstep : ∀ q, 1 ≤ q → 2*q ≤ m → separateCost m q ≤ U q - U (2*q))
    (hcap : ∀ q : ℕ, 1 ≤ q → (m:ℝ) * totalCost (overlapCut m) ≤
      (q:ℝ) * (overlapCut m:ℝ)^2 → U q ≤ B) :
    fullBlocks m (separateCost m) a -
      fullBlocks m (coreReading m (separateCost m)) a ≤ min B (U a) := by
  conv_lhs => lhs; rw [fullBlocks]
  conv_lhs => rhs; rw [fullBlocks]
  split
  · rename_i h
    have ih := fullBlocks_cut_bound m (2*a) (by omega) U hu B hB hstep hcap
    have hs := hstep a ha h.2
    have hi := ih.trans (min_le_right _ _)
    rw [add_sub_add_comm, coreReading]
    split
    · simp only [sub_self, zero_add]
      exact le_min (ih.trans (min_le_left _ _))
        (hi.trans (sub_nonneg.mp ((separateCost_nonneg m a).trans hs)))
    · rename_i hn
      rw [sub_zero, min_eq_right (hcap a ha (le_of_not_gt hn))]
      linarith only [hi, hs]
  · simpa using le_min hB (hu a)
termination_by m-a
decreasing_by omega

end PrimeGeometry.Layers
