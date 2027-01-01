module

public import StretchDual

/-!
# Keeping cancellation between consecutive stretches

A tag specifies which signed stretch totals are added before taking
absolute values. Pair successive nonzero stretches by their order of
appearance in a block. If one stretch remains, it contributes alone.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- Combine stretch totals sharing a tag, then sum absolute values. -/
noncomputable def groupedMass (p v : ℕ → ℝ) (a b : ℕ) (tag : ℕ → ℕ) : ℝ :=
  ∑ t ∈ (range (b+1)).image tag, |∑ i ∈ range (b+1) with tag i = t, runValue p v a b i|

private theorem sum_tags (tag : ℕ → ℕ) (b : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ (range (b+1)).image tag, ∑ i ∈ range (b+1) with tag i = t, f i =
      ∑ i ∈ range (b+1), f i :=
  sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem tag hi) f

/-- The absolute value of the whole comparison is bounded by any grouped mass. -/
theorem groupedMass_lower (p v : ℕ → ℝ) (a b : ℕ) (tag : ℕ → ℕ) :
    |∑ q ∈ Ico a b, p (q+1) * (v q - v (q+1))| ≤ groupedMass p v a b tag := by
  have he := runValue_weighted p v a b (fun _ => 1)
  simp only [one_mul] at he
  rw [← he, ← sum_tags tag b (runValue p v a b), groupedMass]
  exact abs_sum_le_sum_abs _ _

/-- Grouping preserves at least the cancellation already present in each stretch. -/
theorem groupedMass_upper (p v : ℕ → ℝ) (a b : ℕ) (tag : ℕ → ℕ) :
    groupedMass p v a b tag ≤ runMass p v a b := by
  rw [runMass, ← sum_tags tag b (fun i => |runValue p v a b i|), groupedMass]
  exact sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _

/-- Rank the stretch labels actually used by nonzero coefficients and
give each consecutive pair a common tag. Zeros break stretches but do
not consume a place in a pair. -/
noncomputable def pairTag (p : ℕ → ℝ) (a b i : ℕ) : ℕ :=
  let labels := ((Ico a b).filter fun q => p (q+1) ≠ 0).image fun q => runIndex p (q+1)
  (labels.filter fun j => j < i).card / 2

/-- Pair consecutive stretches within a complete prime-density block. -/
noncomputable def pairedStretchMass (m a : ℕ) : ℝ :=
  let p := centredPrefix m a
  groupedMass p (bandDensity m) a (2*a) (pairTag p a (2*a))

theorem pairedStretchMass_lower (m a : ℕ) :
    |neighbourComparison m a| ≤ pairedStretchMass m a :=
  groupedMass_lower (centredPrefix m a) (bandDensity m) a (2*a)
    (pairTag (centredPrefix m a) a (2*a))

theorem pairedStretchMass_upper (m a : ℕ) :
    pairedStretchMass m a ≤ stretchMass m a :=
  groupedMass_upper (centredPrefix m a) (bandDensity m) a (2*a)
    (pairTag (centredPrefix m a) a (2*a))

end PrimeGeometry.Layers
