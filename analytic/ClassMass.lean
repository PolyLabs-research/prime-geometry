module

public import CommonCentre

/-!
# The complete alternating sums across all widths

Choose the sign of each test value to match its merged coefficient.
The endpoint bound then controls even the sum of magnitudes, before
any cancellation between widths or classes.
-/

public section

namespace PrimeGeometry.Layers

open Finset Real

private theorem class_root (m u U : ℕ) (hu : u ≤ U) :
    √(↑(m^2/u) : ℝ) * u ≤ m * √(U:ℝ) := by
  have hb : m^2/u * u^2 ≤ m^2 * U := by
    rw [sq u, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.div_mul_le_self _ _) hu
  have hs := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr hb)
  simpa only [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by positivity : 0 ≤ (↑(m^2/u) : ℝ)),
    Real.sqrt_mul (by positivity : 0 ≤ (m:ℝ)^2), Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) u),
    Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) m)] using hs

/-- Apply the signed boundary estimate to absolute costs by choosing
a separate sign for each merged width. -/
theorem class_width_mass (m a r d e : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (g : ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ u : ℕ, a ≤ u → u ≤ 2*a*r → |g u| ≤ B / u) :
    (∑ u ∈ Ioc 0 (2*a*r), |mergedWidth m a r d e u * g u|) ≤
      (12 * removalHarm (overlapCut m) * removalHarm r + 2) * B := by
  let f := fun u => if 0 ≤ mergedWidth m a r d e u * g u
    then g u else -g u
  have ht : (∑ u ∈ Ioc 0 (2*a*r), |mergedWidth m a r d e u * g u|) =
      widthForm m a r d e f := by
    rw [widthForm_merged m a r d e ha hl hd he hg]
    refine sum_congr rfl fun u _ => ?_
    unfold f
    split_ifs with hu
    · exact abs_of_nonneg hu
    · rw [mul_neg, abs_of_neg (lt_of_not_ge hu)]
  rw [ht, widthForm]
  refine (le_abs_self _).trans (boundary_scalar m a r d e ha hl hd he hg f hb ?_)
  intro u hlu huu
  have hf : |f u| = |g u| := by unfold f; split_ifs <;> simp
  rw [hf]
  exact h u hlu huu

/-- Every complete alternating contribution can be charged separately
at a cost of the square root of the maximum width times the harmonic factors. -/
theorem class_alt_mass (m a r d e : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n : ℕ, |alt n thetaError| ≤ C * √(n:ℝ)) :
    (∑ u ∈ Ioc 0 (2*a*r), |mergedWidth m a r d e u * alt (m^2/u) thetaError|) ≤
      (12 * removalHarm (overlapCut m) * removalHarm r + 2) *
        (C * m * √(↑(2*a*r) : ℝ)) := by
  refine class_width_mass m a r d e ha hl hd he hg
    (fun u => alt (m^2/u) thetaError) (by positivity) ?_
  intro u hlu huu
  have hu := ha.trans hlu
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (h _) (Nat.cast_nonneg u)).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (class_root m u _ huu) hc

end PrimeGeometry.Layers
