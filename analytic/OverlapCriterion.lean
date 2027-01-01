module

public import OverlapFilter
public import OverlapAbsolute
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The signed overlap criterion

The full three-height sum has square-root cancellation. Consequently
the overlap sum needs exactly the same bound as the first comparison.
Taking absolute values row by row already costs linear growth.
-/

public section

namespace PrimeGeometry.Layers

open Finset Real

/-- When the two terms together are small, either can serve as the test. -/
theorem overlap_transfer (T : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ m : ℕ, 2 ≤ m → |tilted thetaError (m^2) + T m| ≤ B * (m * log (m:ℝ)^2)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m → |T m| ≤ C * (m * log (m:ℝ)^2)) ↔
      RiemannHypothesis := by
  rw [← first_theta_iff_RH]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨B+C, by positivity, fun m hm => ?_⟩
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (hs m hm), abs_le.mp (h m hm)]
  · rintro ⟨C,hC,h⟩
    refine ⟨B+C, by positivity, fun m hm => ?_⟩
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (hs m hm), abs_le.mp (h m hm)]

/-- A bound for the signed rows at or below m²/12 is equivalent to RH. -/
theorem overlap_iff_RH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
      |overlapTail thetaError (m^2)| ≤ C * (m * log (m:ℝ)^2)) ↔ RiemannHypothesis := by
  obtain ⟨C,hC,h⟩ := overlap_cancellation
  refine overlap_transfer (fun m => overlapTail thetaError (m^2)) (B := 8*C)
    (by positivity) fun m hm => ?_
  refine (h (m^2)).trans ?_
  rw [Nat.cast_pow, sqrt_sq (by positivity)]
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 1/2 ≤ log (m:ℝ) := by linarith [log_two_gt_d9, log_le_log (by norm_num) hm']
  have hs : 1/4 ≤ log (m:ℝ)^2 := by nlinarith
  have hm₂ : (m:ℝ) + 1 ≤ 8 * (m * log (m:ℝ)^2) := by
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)]
  linarith only [mul_le_mul_of_nonneg_left hm₂ hC]

/-- Even composite rows in the first three surviving quotient bands
suffice for the lower bound on the absolute cost. -/
theorem overlap_tail_absolute (t : ℕ) (ht : 1 ≤ t) :
    let n : ℕ := (60*t)^2
    (n:ℝ) / 60 ≤ ∑ j ∈ Ioc 0 (n/12),
      |(deepMask (n/j) : ℝ) * (thetaError j - thetaError (j-1))| :=
  overlap_deep_lower deepMask (by decide) (by decide) (by decide) t ht

end PrimeGeometry.Layers
