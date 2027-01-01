module

public import ShiftCriterion

/-!
# A single input window for both relocated tests

Rebuild the prime sum in a density from a supplied error table.
Agreement with the actual error up through ⌊m² / shiftLimit m⌋ suffices
for every reading, including the unchanged late stretches.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

noncomputable def inputDensity (f : ℕ → ℝ) (m q : ℕ) : ℝ :=
  bandDiff (fun j => f j + (j:ℝ)) (m^2) q / bandLength m q

noncomputable def windowCost (m : ℕ) (f : ℕ → ℝ) (a : ℕ) : ℝ :=
  if a < shiftLimit m then |shiftedBand m a (shiftDepth m a) f|
  else if overlapCut m*m ≤ a^2 then runMass (centredPrefix m a) (inputDensity f m) a (2*a)
  else |frozenBand m a f (m^2)|

noncomputable def windowReading (m : ℕ) (f : ℕ → ℝ) (a : ℕ) : ℝ :=
  if a < shiftLimit m then shiftedBand m a (shiftDepth m a) f
  else if overlapCut m*m ≤ a^2 then
    ∑ q ∈ Ico a (2*a), centredPrefix m a (q+1) * (inputDensity f m q - inputDensity f m (q+1))
  else frozenBand m a f (m^2)

private theorem inputDensity_eq (m : ℕ) (hm : 1 ≤ m) (f : ℕ → ℝ)
    (h : ∀ j, j ≤ m^2 / shiftLimit m → f j = thetaError j)
    (q : ℕ) (hq : shiftLimit m ≤ q) : inputDensity f m q = bandDensity m q := by
  have he (i : ℕ) (hi : shiftLimit m ≤ i) :
      f (m^2/i) + (↑(m^2/i:ℕ):ℝ) = Chebyshev.theta (↑(m^2/i:ℕ)) := by
    rw [h _ (Nat.div_le_div_left hi (shiftLimit_pos m hm)), thetaError, sub_add_cancel]
  unfold inputDensity bandDensity bandPrime bandDiff
  dsimp only
  rw [he q hq, he (q+1) (by omega)]

theorem window_group (m : ℕ) (hm : 1 ≤ m) (f : ℕ → ℝ)
    (h : ∀ j, j ≤ m^2 / shiftLimit m → f j = thetaError j)
    (a : ℕ) (ha : 1 ≤ a) :
    windowCost m f a = movedCost m a ∧ windowReading m f a = movedReading m a := by
  have hp := shiftLimit_pos m hm
  unfold windowCost movedCost windowReading movedReading
  split
  · rw [shiftedBand_congr m a ha f thetaError
      (fun j hj => h j (hj.trans (Nat.div_le_div_left (Nat.le_succ _) hp)))]
    exact ⟨rfl,rfl⟩
  · rename_i hs
    unfold separateCost blockReading
    split
    · have he := inputDensity_eq m hm f h
      constructor
      · unfold stretchMass runMass
        refine sum_congr rfl fun i _ => congrArg abs ?_
        unfold runValue
        refine sum_congr rfl fun q hq => ?_
        have hqa := (mem_Ico.mp hq).1
        rw [he q (by omega), he (q+1) (by omega)]
      · unfold neighbourComparison
        refine sum_congr rfl fun q hq => ?_
        have hqa := (mem_Ico.mp hq).1
        rw [he q (by omega), he (q+1) (by omega)]
    · rw [frozenBand_congr m a hp (le_of_not_gt hs) ha f thetaError h, frozenBand_square]
      exact ⟨rfl,rfl⟩

private theorem full_congr (m a : ℕ) (ha : 1 ≤ a) (f g : ℕ → ℝ)
    (h : ∀ q, 1 ≤ q → f q = g q) :
    fullBlocks m (coreReading m f) a = fullBlocks m (coreReading m g) a := by
  conv_lhs => rw [fullBlocks]
  conv_rhs => rw [fullBlocks]
  split
  · rw [full_congr m (2*a) (by omega) f g h]
    simp only [coreReading, h a ha]
  · rfl
termination_by m-a
decreasing_by omega

/-- Entries above the window may be filled in arbitrarily, for instance with zero. -/
theorem window_tests (m : ℕ) (hm : 1 ≤ m) (f : ℕ → ℝ)
    (h : ∀ j, j ≤ m^2 / shiftLimit m → f j = thetaError j) :
    fullBlocks m (coreReading m (windowCost m f)) (15 * overlapLevel m) = movedCore m ∧
    fullBlocks m (coreReading m (windowReading m f)) (15 * overlapLevel m) = movedSigned m := by
  have ha : 1 ≤ 15 * overlapLevel m := by unfold overlapLevel; omega
  exact ⟨full_congr m _ ha _ _ fun q hq => (window_group m hm f h q hq).1,
    full_congr m _ ha _ _ fun q hq => (window_group m hm f h q hq).2⟩

end PrimeGeometry.Layers
