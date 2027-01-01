module

public import OverlapMask
public import FirstTheta

/-!
# Absolute values lose too much even after combining overlapping intervals

For n = (42t)² the quotient-six band contains exactly n/84 even integers.
Each contributes a full unit to the unsigned sum, since the coefficient is
one and none of these even integers is prime.
For n = (60t)² we apply the same count to quotients 12 through 14,
where a common weight of two gives a contribution of n/60.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem even_theta_step (r : ℕ) (hr : 2 ≤ r) :
    thetaError (2*r) - thetaError (2*r-1) = -1 := by
  have hp : ¬ Nat.Prime (2*r) := by
    intro h
    have := h.eq_two_or_odd
    omega
  have hstep (j : ℕ) (hj : ¬ Nat.Prime (j+1)) :
      thetaError (j+1) - thetaError j = -1 := by
    simp only [thetaError, Chebyshev.theta, Nat.floor_natCast, sum_filter,
      sum_Ioc_succ_top (Nat.zero_le j), ite_eq_right hj, add_zero]
    push_cast
    ring
  have he : 2*r-1+1 = 2*r := by omega
  simpa only [he] using hstep (2*r-1) (by rwa [he])

/-- An interval of even composite rows with a common coefficient gives a lower
bound independent of all the other rows. -/
private theorem even_band_lower (w : ℕ → ℤ) (n k a b : ℕ) (x : ℤ)
    (ha : 1 ≤ a) (hb : 2*b ≤ k)
    (hw : ∀ r ∈ Ioc a b, w (n/(2*r)) = x) :
    (↑(b-a) : ℝ) * |(x:ℝ)| ≤ ∑ j ∈ Ioc 0 k,
      |(w (n/j) : ℝ) * (thetaError j - thetaError (j-1))| := by
  have hsub : (Ioc a b).image (fun r => 2*r) ⊆ Ioc 0 k := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
    rw [mem_Ioc]
    have := mem_Ioc.mp hr
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _))
  rw [sum_image (by intro p _ q _ h; dsimp at h; omega)]
  calc
    _ = ∑ _r ∈ Ioc a b, |(x:ℝ)| := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
    _ ≤ _ := by
      refine sum_le_sum fun r hr => ?_
      have := mem_Ioc.mp hr
      rw [hw r hr, even_theta_step r (by omega), mul_neg_one, abs_neg]

/-- A linear lower bound for the sum of absolute row contributions in the tail. -/
theorem overlap_absolute_lower (t : ℕ) (ht : 1 ≤ t) :
    let n : ℕ := (42*t)^2
    (n:ℝ) / 84 ≤ ∑ j ∈ Ioc 0 (n/6),
      |(overlapMask (n/j) : ℝ) * (thetaError j - thetaError (j-1))| := by
  intro n
  have hn : n = 1764 * t^2 := by unfold n; ring
  have ht' : 0 < t^2 := by positivity
  have hw (r : ℕ) (hr : r ∈ Ioc (126*t^2) (147*t^2)) : overlapMask (n/(2*r)) = 1 := by
    have := mem_Ioc.mp hr
    have hq : n / (2*r) = 6 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hq]
    decide
  refine le_trans ?_ (even_band_lower _ _ _ _ _ _ (by omega) (by omega) hw)
  rw [show 147*t^2 - 126*t^2 = 21*t^2 by omega, hn]
  push_cast
  rw [abs_one]
  exact le_of_eq (by ring)

/-- If three consecutive quotient bands from 12 through 14 have weight two,
their even composite rows alone contribute at least one sixtieth of n. -/
theorem overlap_deep_lower (w : ℕ → ℤ) (h12 : w 12 = 2) (h13 : w 13 = 2)
    (h14 : w 14 = 2) (t : ℕ) (ht : 1 ≤ t) :
    let n : ℕ := (60*t)^2
    (n:ℝ) / 60 ≤ ∑ j ∈ Ioc 0 (n/12),
      |(w (n/j) : ℝ) * (thetaError j - thetaError (j-1))| := by
  intro n
  have hn : n = 3600 * t^2 := by unfold n; ring
  have ht' : 0 < t^2 := by positivity
  have hw (r : ℕ) (hr : r ∈ Ioc (120*t^2) (150*t^2)) : w (n/(2*r)) = 2 := by
    have := mem_Ioc.mp hr
    have hr' : 0 < 2*r := by omega
    have hlo : 12 ≤ n / (2*r) := (Nat.le_div_iff_mul_le hr').mpr (by omega)
    have hhi : n / (2*r) < 15 := (Nat.div_lt_iff_lt_mul hr').mpr (by omega)
    rcases (show n/(2*r) = 12 ∨ n/(2*r) = 13 ∨ n/(2*r) = 14 by omega) with h | h | h
    · rwa [h]
    · rwa [h]
    · rwa [h]
  refine le_trans ?_ (even_band_lower _ _ _ _ _ _ (by omega) (by omega) hw)
  rw [show 150*t^2 - 120*t^2 = 30*t^2 by omega, hn]
  push_cast
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact le_of_eq (by ring)

end PrimeGeometry.Layers
