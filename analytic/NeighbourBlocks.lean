module

public import NeighbourDrift
public import NeighbourAverage

/-!
# Removing the density of the group as a whole

Use the comparison of neighbouring densities only after a² ≥ Km.
The error of this substitution is bounded even when we sum its
absolute value across all complete doubling blocks.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- Sum over the complete blocks [a,2a), [2a,4a), ... ending by m. -/
noncomputable def fullBlocks (m : ℕ) (f : ℕ → ℝ) (a : ℕ) : ℝ :=
  if 0 < a ∧ 2*a ≤ m then f a + fullBlocks m f (2*a) else 0
termination_by m - a
decreasing_by omega

/-- Keep the signed total at the first few scales. Later blocks
need only the changes of density within each block. -/
noncomputable def blockReading (m a : ℕ) : ℝ :=
  if overlapCut m * m ≤ a^2 then neighbourComparison m a
  else bandTotal m a (2*a) thetaError

noncomputable def blockLoss (m a : ℕ) : ℝ :=
  |bandTotal m a (2*a) thetaError - blockReading m a|

/-- Separate the summable costs of the real lengths and the integer endpoints. -/
theorem blockLoss_late (m a : ℕ) (ha : 1 ≤ a) (hm : 2*a ≤ m)
    (hl : overlapCut m * m ≤ a^2) :
    blockLoss m a ≤ 33 * (overlapCut m:ℝ)^3 * (m:ℝ)^2 / (a:ℝ)^2 +
      9 * (overlapCut m:ℝ)^2 * a := by
  rw [blockLoss, blockReading, ite_eq_left hl, neighbour_identity m a ha hm,
    add_sub_cancel_left, abs_mul]
  refine (mul_le_mul (blockDensity_bound m a ha hm) (blockDrift_bound m a ha)
    (abs_nonneg _) (by norm_num)).trans ?_
  exact le_of_eq (by ring)

/-- The geometric part of the remaining cost is capped at the transition
between the two choices of reading. -/
private noncomputable def budget (m a : ℕ) : ℝ :=
  min (44 * (overlapCut m:ℝ)^2 * m) (44 * (overlapCut m:ℝ)^3 * (m:ℝ)^2 / (a:ℝ)^2)

private theorem budget_late (m a : ℕ) (ha : 1 ≤ a) (hl : overlapCut m * m ≤ a^2) :
    budget m a = 44 * (overlapCut m:ℝ)^3 * (m:ℝ)^2 / (a:ℝ)^2 := by
  have hl' : (overlapCut m:ℝ) * m ≤ (a:ℝ)^2 := by exact_mod_cast hl
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  apply min_eq_right
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hl'
    (by positivity : 0 ≤ 44 * (overlapCut m:ℝ)^2 * m)]

private theorem loss_step (m a : ℕ) (ha : 1 ≤ a) (hm : 2*a ≤ m) :
    blockLoss m a + budget m (2*a) ≤
      budget m a + 9 * (overlapCut m:ℝ)^2 * a := by
  by_cases hl : overlapCut m * m ≤ a^2
  · have hl' : overlapCut m * m ≤ (2*a)^2 := hl.trans (by gcongr; omega)
    rw [budget_late m a ha hl, budget_late m (2*a) (by omega) hl', Nat.cast_mul, Nat.cast_ofNat]
    refine (add_le_add (blockLoss_late m a ha hm hl) le_rfl).trans ?_
    exact le_of_eq (by ring)
  · have hle : budget m (2*a) ≤ budget m a := by
      unfold budget
      apply min_le_min le_rfl
      gcongr
      omega
    rw [blockLoss, blockReading, ite_eq_right hl, sub_self, abs_zero, zero_add]
    exact hle.trans (le_add_of_nonneg_right (by positivity))

private theorem loss_budget (m a : ℕ) (ha : 1 ≤ a) (ham : a ≤ m) :
    fullBlocks m (blockLoss m) a ≤
      budget m a + 9 * (overlapCut m:ℝ)^2 * ((m:ℝ) - a) := by
  rw [fullBlocks]
  split
  · rename_i h
    have hi := loss_budget m (2*a) (by omega) h.2
    rw [Nat.cast_mul, Nat.cast_ofNat] at hi
    linarith only [hi, loss_step m a ha h.2]
  · have hp : 0 ≤ (m:ℝ) - a := sub_nonneg.mpr (by exact_mod_cast ham)
    unfold budget
    positivity
termination_by m-a
decreasing_by omega

/-- No cancellation between different groups is needed to pay for
the discarded means. This also covers the empty range. -/
theorem blockLoss_sum (m a : ℕ) (ha : 1 ≤ a) :
    fullBlocks m (blockLoss m) a ≤ 53 * (overlapCut m:ℝ)^2 * m := by
  by_cases ham : a ≤ m
  · refine (loss_budget m a ha ham).trans ?_
    have hl : budget m a ≤ 44 * (overlapCut m:ℝ)^2 * m := min_le_left _ _
    linarith only [hl, show 0 ≤ (overlapCut m:ℝ)^2 * a by positivity]
  · rw [fullBlocks, ite_eq_right (by omega)]
    positivity

end PrimeGeometry.Layers
