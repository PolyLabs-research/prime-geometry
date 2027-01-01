module

public import StretchDual
public import StretchAbel

/-!
# Cancellation within stretches of the centred prefix

The absolute sum of the stretch subtotals is bounded by a sum of
absolute deviations at the original bands. There is no multiplier
depending on the number of sign changes.
-/

public section

namespace PrimeGeometry.Layers

open Finset

/-- A single reference level works for all stretches simultaneously. -/
theorem runMass_upper (p v : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (ha : p a = 0) (hb : p b = 0) (c : ℝ) :
    runMass p v a b ≤ ∑ q ∈ Ico a b, |p (q+1) - p q| * |v q - c| := by
  obtain ⟨s,hs,h⟩ := runMass_dual p v a b
  rw [h]
  exact (le_abs_self _).trans (run_abel_bound p v s a b hab ha hb hs c)

/-- The absolute reading of the complete group is bounded by the sum
of the absolute readings of its stretches. -/
theorem stretchMass_lower (m a : ℕ) :
    |neighbourComparison m a| ≤ stretchMass m a :=
  runMass_lower _ _ _ _

/-- The coefficient of a band after centring is its change in prefix. -/
theorem centredPrefix_step (m a q : ℕ) (hq : a ≤ q) :
    centredPrefix m a (q+1) - centredPrefix m a q =
      (bandWeight m q - meanWeight m a) * bandLength m q := by
  unfold centredPrefix
  rw [sum_Ico_succ_top hq, add_sub_cancel_left]

/-- Bound every stretch together by deviations from any prime log density c.
The denominator is the exact number of integer rows in each band. -/
theorem stretchMass_upper (m a : ℕ) (ha : 1 ≤ a) (hm : 2*a ≤ m) (c : ℝ) :
    stretchMass m a ≤ ∑ q ∈ Ico a (2*a),
      |bandWeight m q - meanWeight m a| * |bandPrime m q - c * bandLength m q| := by
  refine (runMass_upper (centredPrefix m a) (bandDensity m) a (2*a) (by omega)
    (by simp [centredPrefix]) (centredPrefix_end m a ha hm) c).trans_eq ?_
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp hq
  have hp := bandLength_pos m q (ha.trans hl) (hu.trans_le hm)
  rw [centredPrefix_step _ _ _ hl, abs_mul, mul_assoc, ← abs_mul, mul_sub,
    bandDensity, mul_div_cancel₀ _ hp.ne', mul_comm (bandLength m q) c]

/-- At reference level one the bound uses the original centred band errors. -/
theorem stretchMass_band_errors (m a : ℕ) (ha : 1 ≤ a) (hm : 2*a ≤ m) :
    stretchMass m a ≤ ∑ q ∈ Ico a (2*a),
      |bandWeight m q - meanWeight m a| * |bandDiff thetaError (m^2) q| := by
  refine (stretchMass_upper m a ha hm 1).trans_eq ?_
  refine sum_congr rfl fun q _ => ?_
  have he : bandPrime m q - 1 * bandLength m q = bandDiff thetaError (m^2) q := by
    unfold bandPrime bandLength bandDiff thetaError
    ring
  rw [he]

end PrimeGeometry.Layers
