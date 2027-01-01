module

public import StairLarge
public import StairSmall

/-!
# Two versions of the staircase criterion with no unspecified constant

For weight w(k) = √k (log k)², the inequality |log R(k) − 3k| < w(k)
for every height from five onwards is equivalent to RH. Four fails it.
Equivalently, among all heights from five on, height five is the unique
maximizer of the normalized error.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Filter Asymptotics

/-- Any fixed multiple on a tail suffices for the converse. -/
theorem RH_of_stair_tail {C : ℝ} {N : ℕ}
    (h : ∀ k : ℕ, N ≤ k → |log (stairPeriod k) - 3 * k| < C * weight k) :
    RiemannHypothesis := by
  apply staircase_isBigO_iff_RH.mp
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ √(k : ℝ) * log (k : ℝ)^2)]
  exact (h k hk).le

/-- The normalized error is less than 4/5 from height six, conditional on RH. -/
theorem stair_tight_of_RH (hRH : RiemannHypothesis) {k : ℕ} (hk : 6 ≤ k) :
    |log (stairPeriod k) - 3 * k| < 4/5 * weight k := by
  rcases lt_or_ge k 74 with h | h
  · exact small_stair_bound_tight hk h
  · exact (large_stair_bound hRH h).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) (weight_pos (by omega)).le)

/-- No choice of constant or starting point is left open. -/
theorem staircase_unit_iff_RH :
    (∀ k : ℕ, 5 ≤ k → |log (stairPeriod k) - 3 * k| < √(k : ℝ) * log (k : ℝ)^2) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    exact RH_of_stair_tail (C := 1) (N := 5) fun k hk => by rw [one_mul]; exact h k hk
  · intro hRH k hk
    rcases eq_or_lt_of_le hk with rfl | h
    · exact small_stair_bound le_rfl (by decide)
    · exact (stair_tight_of_RH hRH h).trans_le
        (mul_le_of_le_one_left (weight_pos (by omega)).le (by norm_num))

/-- Unit coefficient and a variable starting height. -/
theorem staircase_start_iff (N : ℕ) :
    (∀ k : ℕ, N ≤ k → |log (stairPeriod k) - 3 * k| < √(k : ℝ) * log (k : ℝ)^2) ↔
      5 ≤ N ∧ RiemannHypothesis := by
  constructor
  · intro h
    refine ⟨?_, RH_of_stair_tail (C := 1) (N := N) fun k hk => by rw [one_mul]; exact h k hk⟩
    by_contra! hN
    exact four_exceeds_unit.not_ge (h 4 (by omega)).le
  · rintro ⟨hN, hRH⟩ k hk
    exact staircase_unit_iff_RH.mpr hRH k (hN.trans hk)

/-- Absolute error divided by the von Koch weight. -/
noncomputable def stairRatio (k : ℕ) : ℝ :=
  |log (stairPeriod k) - 3 * k| / weight k

/-- The constant here is the actual error ratio at height five. It exceeds
every later ratio exactly when RH holds. -/
theorem staircase_record_iff_RH :
    (∀ k : ℕ, 5 < k → stairRatio k < stairRatio 5) ↔ RiemannHypothesis := by
  have h5 : 4/5 < stairRatio 5 :=
    (lt_div_iff₀ (weight_pos (by decide : 2 ≤ 5))).mpr five_exceeds_four_fifths
  constructor
  · intro h
    exact RH_of_stair_tail (C := stairRatio 5) (N := 6) fun k hk =>
      (div_lt_iff₀ (weight_pos (by omega : 2 ≤ k))).mp (h k hk)
  · intro hRH k hk
    exact lt_trans ((div_lt_iff₀ (weight_pos (by omega : 2 ≤ k))).mpr
      (stair_tight_of_RH hRH hk)) h5

end PrimeGeometry.Layers
