module

public import CombinedTail

/-!
# The two questions left on the retained groups

The unpaired bound is equivalent to its restriction to the retained
groups. Keeping the signs on the same groups gives a separate test
equivalent to RH. No estimate on the retained groups is assumed in
either equivalence.
-/

public section

namespace PrimeGeometry.Layers

open Real

/-- Cutting off the suffix preserves the full unpaired problem in both directions. -/
theorem combinedCore_iff_totalSeparateCost :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m → combinedCore m ≤ C * (m * log (m:ℝ)^2)) ↔
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m → totalSeparateCost m ≤ C * (m * log (m:ℝ)^2)) := by
  constructor
  · rintro ⟨C, hc, h⟩
    refine ⟨C + 3375, by positivity, fun m hm => ?_⟩
    linarith only [h m hm, combined_tail_log m hm]
  · rintro ⟨C, hc, h⟩
    exact ⟨C, hc, fun m hm => (combinedCore_le_totalSeparateCost m).trans (h m hm)⟩

/-- No pairing, local cap or bound on the omitted groups is required here. -/
theorem RH_of_combinedCore {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ m : ℕ, 2 ≤ m → combinedCore m ≤ C * (m * log (m:ℝ)^2)) :
    RiemannHypothesis := by
  obtain ⟨_, hD, hd⟩ := combinedCore_iff_totalSeparateCost.mp ⟨C, hc, h⟩
  exact RH_of_totalSeparateCost hD hd

/-- The signed sum changes by at most the entire absolute cost removed. -/
theorem signedCore_error (m : ℕ) (hm : 2 ≤ m) :
    |neighbourTest m - signedCore m| ≤ 3375 * (m * log (m:ℝ)^2) :=
  (signedCore_error_le_omission m).trans (combined_tail_log m hm)

/-- Only the signed version of the shortened test has a proved RH converse. -/
theorem signedCore_iff_RH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m → |signedCore m| ≤ C * (m * log (m:ℝ)^2)) ↔
      RiemannHypothesis := by
  rw [← neighbourTest_iff_RH]
  constructor
  · rintro ⟨C, hc, h⟩
    refine ⟨C + 3375, by positivity, fun m hm => ?_⟩
    rw [add_mul]
    simpa only [add_sub_cancel] using
      (abs_add_le (signedCore m) (neighbourTest m - signedCore m)).trans
        (add_le_add (h m hm) (signedCore_error m hm))
  · rintro ⟨C, hc, h⟩
    refine ⟨C + 3375, by positivity, fun m hm => ?_⟩
    rw [add_mul]
    have he := signedCore_error m hm
    rw [abs_sub_comm] at he
    simpa only [add_sub_cancel] using
      (abs_add_le (neighbourTest m) (signedCore m - neighbourTest m)).trans
        (add_le_add (h m hm) he)

end PrimeGeometry.Layers
