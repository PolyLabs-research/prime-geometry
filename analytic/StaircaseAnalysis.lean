module

public import StairSharp
public import StairSquares

/-!
# Reducing the explicit staircase criterion to square heights

The upper bound at each square uses RH. Interpolation in the other
direction needs only monotonicity and the bound on those squares.
-/

public section

namespace PrimeGeometry.Layers

open Real

/-- Testing the unit inequality only at square heights k = m² is sufficient.
The first allowable index is m = 3, since m = 2 gives height four. -/
theorem staircase_square_unit_iff_RH :
    (∀ m : ℕ, 3 ≤ m →
      |log (stairPeriod (m^2)) - 3 * (m : ℝ)^2| < 4 * (m * log (m : ℝ)^2)) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply staircase_squares_iff_RH.mp
    let C := |log (stairPeriod (2^2)) - 3 * (2 : ℝ)^2| / (2 * log 2^2)
    refine ⟨max 4 C, le_max_of_le_left (by norm_num), fun m hm => ?_⟩
    rcases eq_or_lt_of_le hm with rfl | h3
    · push_cast
      have hl := log_pos (by norm_num : (1 : ℝ) < 2)
      exact (div_le_iff₀ (by positivity : 0 < 2 * log 2^2)).mp (le_max_right _ C)
    · exact (h m h3).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro hRH m hm
    have h := staircase_unit_iff_RH.mpr hRH (m^2) (by nlinarith)
    rw [Nat.cast_pow, sqrt_sq (by positivity), log_pow, Nat.cast_ofNat] at h
    linarith

end PrimeGeometry.Layers
