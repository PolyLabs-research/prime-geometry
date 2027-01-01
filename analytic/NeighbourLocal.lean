module

public import NeighbourBlocks
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A sufficient bound for individual doubling blocks

The complete blocks start at a, 2a, 4a and so on. Doubling reduces
log m − log a by log 2, so a local bound of order m log m fits
the total allowance of order m log² m.
-/

public section

namespace PrimeGeometry.Layers

open Real

/-- A uniform bound on the visited terms costs at most twice the
logarithmic distance between the first index and the upper limit. -/
theorem fullBlocks_log_bound (m a : ℕ) (ha : 1 ≤ a) (ham : a ≤ m)
    (f : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : ℕ, 2 * (a * 2^i) ≤ m → |f (a * 2^i)| ≤ B) :
    |fullBlocks m f a| ≤ 2 * B * (log (m:ℝ) - log (a:ℝ)) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  rw [fullBlocks]
  split
  · rename_i hs
    have h₀ : |f a| ≤ B := by simpa using h 0 (by simpa using hs.2)
    have hnext (i : ℕ) (hi : 2 * (2*a * 2^i) ≤ m) : |f (2*a * 2^i)| ≤ B := by
      have he : 2*a * 2^i = a * 2^(i+1) := by rw [pow_succ]; ring
      rw [he] at hi ⊢
      exact h (i+1) hi
    have ih := fullBlocks_log_bound m (2*a) (by omega) hs.2 f hB hnext
    rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) ha'.ne'] at ih
    refine (abs_add_le _ _).trans ((add_le_add h₀ ih).trans ?_)
    have hl : 1 ≤ 2 * log 2 := by linarith [log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left hl hB]
  · rw [abs_zero]
    have hl := log_le_log ha' (show (a:ℝ) ≤ m by exact_mod_cast ham)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hl)
termination_by m - a
decreasing_by omega

/-- It suffices to bound individual terms only at the visited starts a·2ⁱ. -/
theorem fullBlocks_dyadic_bound (m a : ℕ) (hm : 2 ≤ m) (ha : 1 ≤ a)
    (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : ℕ, 2 * (a * 2^i) ≤ m → |f (a * 2^i)| ≤ C * (m * log (m:ℝ))) :
    |fullBlocks m f a| ≤ 2*C * (m * log (m:ℝ)^2) := by
  have hl : 0 ≤ log (m:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  by_cases ham : a ≤ m
  · have hB : 0 ≤ C * (m * log (m:ℝ)) := by positivity
    refine (fullBlocks_log_bound m a ha ham f hB h).trans ?_
    linarith only [mul_nonneg hB (log_natCast_nonneg a)]
  · rw [fullBlocks, ite_eq_right (by omega), abs_zero]
    positivity

/-- A bound for all admissible block starts is also sufficient. -/
theorem fullBlocks_local_bound (m a : ℕ) (hm : 2 ≤ m) (ha : 1 ≤ a)
    (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℕ, a ≤ t → 2*t ≤ m → |f t| ≤ C * (m * log (m:ℝ))) :
    |fullBlocks m f a| ≤ 2*C * (m * log (m:ℝ)^2) := by
  refine fullBlocks_dyadic_bound m a hm ha f hC fun i hi => ?_
  exact h _ (Nat.le_mul_of_pos_right _ (by positivity)) hi

end PrimeGeometry.Layers
