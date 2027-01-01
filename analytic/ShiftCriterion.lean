module

public import ShiftCore

/-!
# Replacing the largest rows in the retained tests

The same signed approximation works inside an absolute value. Sum
these errors over the complete groups before applying either criterion.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real

noncomputable def movedReading (m a : ℕ) : ℝ :=
  if a < shiftLimit m then shiftedBand m a (shiftDepth m a) thetaError
  else blockReading m a

noncomputable def movedCost (m a : ℕ) : ℝ :=
  if a < shiftLimit m then |shiftedBand m a (shiftDepth m a) thetaError|
  else separateCost m a

noncomputable def movedSigned (m : ℕ) : ℝ :=
  fullBlocks m (coreReading m (movedReading m)) (15 * overlapLevel m)

noncomputable def movedCore (m : ℕ) : ℝ :=
  fullBlocks m (coreReading m (movedCost m)) (15 * overlapLevel m)

/-- Absolute values applied after the move do not increase its price. -/
theorem movedCost_error (m a : ℕ) :
    |separateCost m a - movedCost m a| ≤ shiftCharge m a := by
  rw [movedCost, shiftCharge]
  split
  · rename_i hs
    rw [separateCost, ite_eq_right (not_le.mpr (shift_early m a hs))]
    exact abs_abs_sub_abs_le_abs_sub _ _
  · simp

theorem movedReading_error (m a : ℕ) :
    |blockReading m a - movedReading m a| = shiftCharge m a := by
  rw [movedReading, shiftCharge]
  split
  · rename_i hs
    rw [blockReading, ite_eq_right (not_le.mpr (shift_early m a hs))]
  · simp

private theorem sum_diff (m a : ℕ) (f g : ℕ → ℝ)
    (h : ∀ q, |f q - g q| ≤ shiftCharge m q) :
    |fullBlocks m (coreReading m f) a - fullBlocks m (coreReading m g) a| ≤
      fullBlocks m (shiftCharge m) a := by
  conv_lhs => arg 1; lhs; rw [fullBlocks]
  conv_lhs => arg 1; rhs; rw [fullBlocks]
  conv_rhs => rw [fullBlocks]
  split
  · rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans (add_le_add ?_ (sum_diff m (2*a) f g h))
    unfold coreReading
    split
    · exact h a
    · simpa using (abs_nonneg _).trans (h a)
  · simp
termination_by m-a
decreasing_by omega

theorem movedCore_error (m : ℕ) : |combinedCore m - movedCore m| ≤ shiftTotal m :=
  sum_diff m _ _ _ (movedCost_error m)

theorem movedSigned_error (m : ℕ) : |signedCore m - movedSigned m| ≤ shiftTotal m :=
  sum_diff m _ _ _ fun a => (movedReading_error m a).le

theorem shiftTotal_nonneg (m : ℕ) : 0 ≤ shiftTotal m :=
  (abs_nonneg _).trans (movedCore_error m)

private theorem transfer (f g : ℕ → ℝ)
    (h : ∀ m, |f m - g m| ≤ shiftTotal m) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m → g m ≤ C * (m * log (m:ℝ)^2)) ↔
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m → f m ≤ C * (m * log (m:ℝ)^2)) := by
  obtain ⟨D,hd,hs⟩ := shiftTotal_saving
  have he (m : ℕ) (hm : 2 ≤ m) : |f m - g m| ≤ D * (m * log (m:ℝ)^2) :=
    (h m).trans ((le_mul_of_one_le_right (shiftTotal_nonneg m)
      (le_add_of_nonneg_right (log_natCast_nonneg (overlapCut m)))).trans (hs m hm))
  constructor <;> rintro ⟨C,hc,hC⟩ <;> refine ⟨C+D,by positivity,fun m hm => ?_⟩ <;>
    linarith only [abs_le.mp (he m hm), hC m hm]

/-- The unpaired problem is unchanged by relocating the early groups. -/
theorem movedCore_iff_totalSeparateCost :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m → movedCore m ≤ C * (m * log (m:ℝ)^2)) ↔
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m → totalSeparateCost m ≤ C * (m * log (m:ℝ)^2)) :=
  (transfer combinedCore movedCore movedCore_error).trans combinedCore_iff_totalSeparateCost

theorem RH_of_movedCore {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ m : ℕ, 2 ≤ m → movedCore m ≤ C * (m * log (m:ℝ)^2)) :
    RiemannHypothesis := by
  obtain ⟨_,hd,hD⟩ := movedCore_iff_totalSeparateCost.mp ⟨C,hc,h⟩
  exact RH_of_totalSeparateCost hd hD

/-- With signs retained the new test remains equivalent to RH. -/
theorem movedSigned_iff_RH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m → |movedSigned m| ≤ C * (m * log (m:ℝ)^2)) ↔
    RiemannHypothesis :=
  (transfer (fun m => |signedCore m|) (fun m => |movedSigned m|) fun m =>
    (abs_abs_sub_abs_le_abs_sub _ _).trans (movedSigned_error m)).trans signedCore_iff_RH

end PrimeGeometry.Layers
