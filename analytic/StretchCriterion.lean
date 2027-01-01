module

public import StretchPairs
public import StretchSharp

/-!
# Sufficient estimates after pairing consecutive stretches

The early readings are unchanged. In the later groups keep each pair
of sign stretches together before taking absolute values. Both the sum
of the resulting costs and a uniform per-group estimate give sufficient
conditions. Neither estimate is assumed in the comparison inequalities.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real

/-- In the late groups the cost lies between the signed reading in
absolute value and the sum of absolute individual stretch subtotals. -/
noncomputable def pairedCost (m a : ℕ) : ℝ :=
  if overlapCut m * m ≤ a^2 then pairedStretchMass m a
  else |bandTotal m a (2*a) thetaError|

theorem blockReading_le_pairedCost (m a : ℕ) :
    |blockReading m a| ≤ pairedCost m a := by
  unfold blockReading pairedCost
  split
  · exact pairedStretchMass_lower m a
  · exact le_rfl

/-- Sum the costs over all visited groups without inter-group cancellation. -/
noncomputable def totalPairedCost (m : ℕ) : ℝ :=
  fullBlocks m (pairedCost m) (15 * overlapLevel m)

private theorem blocks_le_pairedCost (m a : ℕ) :
    |fullBlocks m (blockReading m) a| ≤ fullBlocks m (pairedCost m) a := by
  conv_lhs => rw [fullBlocks]
  conv_rhs => rw [fullBlocks]
  split
  · exact (abs_add_le _ _).trans
      (add_le_add (blockReading_le_pairedCost m a) (blocks_le_pairedCost m (2*a)))
  · exact le_of_eq abs_zero
termination_by m-a
decreasing_by omega

theorem neighbourTest_le_totalPairedCost (m : ℕ) :
    |neighbourTest m| ≤ totalPairedCost m :=
  blocks_le_pairedCost m _

/-- It is sufficient to control the sum of the paired costs, allowing
individual groups to exceed the local target. -/
theorem RH_of_totalPairedCost {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ m : ℕ, 2 ≤ m → totalPairedCost m ≤ C * (m * log (m:ℝ)^2)) :
    RiemannHypothesis :=
  neighbourTest_iff_RH.mp ⟨C,hc,fun m hm => (neighbourTest_le_totalPairedCost m).trans (h m hm)⟩

/-- A stronger sufficient condition tests each complete group separately. -/
theorem RH_of_paired_stretches {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ m : ℕ, 2 ≤ m → ∀ i : ℕ, 2 * (15 * overlapLevel m * 2^i) ≤ m →
      pairedCost m (15 * overlapLevel m * 2^i) ≤ C * (m * log (m:ℝ))) :
    RiemannHypothesis :=
  RH_of_neighbour_blocks hc fun m hm i hi =>
    (blockReading_le_pairedCost _ _).trans (h m hm i hi)

/-- Keep the same early costs, but take absolute values on every
individual stretch in a late group. -/
noncomputable def separateCost (m a : ℕ) : ℝ :=
  if overlapCut m * m ≤ a^2 then stretchMass m a
  else |bandTotal m a (2*a) thetaError|

/-- This sum charges nothing for the incomplete group. -/
noncomputable def totalSeparateCost (m : ℕ) : ℝ :=
  fullBlocks m (separateCost m) (15 * overlapLevel m)

private theorem paired_le_separate_blocks (m a : ℕ) :
    fullBlocks m (pairedCost m) a ≤ fullBlocks m (separateCost m) a := by
  conv_lhs => rw [fullBlocks]
  conv_rhs => rw [fullBlocks]
  split
  · refine add_le_add ?_ (paired_le_separate_blocks m (2*a))
    unfold pairedCost separateCost
    split
    · exact pairedStretchMass_upper m a
    · exact le_rfl
  · exact le_rfl
termination_by m-a
decreasing_by omega

theorem totalPairedCost_le_totalSeparateCost (m : ℕ) :
    totalPairedCost m ≤ totalSeparateCost m :=
  paired_le_separate_blocks m _

/-- A total bound suffices even without pairing or imposing a
separate cap on the contribution of each group. -/
theorem RH_of_totalSeparateCost {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ m : ℕ, 2 ≤ m → totalSeparateCost m ≤ C * (m * log (m:ℝ)^2)) :
    RiemannHypothesis :=
  RH_of_totalPairedCost hc fun m hm =>
    (totalPairedCost_le_totalSeparateCost m).trans (h m hm)

end PrimeGeometry.Layers
