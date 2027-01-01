module

public import MixBoundary

/-!
# The cost of crossing zero

The magnitude of the change at the first reversal is the starting
magnitude plus the overshoot. Only the last step is needed to bound
the overshoot, even when many shifts precede it. That step tests one
original quotient band at each boundary.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem reversal_distance {T : ℕ → ℝ} {x y : ℕ} (h : FirstReversal T x)
    (hy : 0 ≤ T 0 * T y) : |T x - T y| = |T y| + |T x| := by
  rcases h with ⟨hz,rfl⟩ | ⟨hs,_⟩
  · simp [hz]
  rcases mul_neg_iff.mp hs with ⟨hp,hm⟩ | ⟨hm,hp⟩
  · have ht := nonneg_of_mul_nonneg_right hy hp
    rw [abs_of_neg (sub_neg.mpr (hm.trans_le ht)), abs_of_nonneg ht, abs_of_neg hm]
    ring
  · have ht := nonpos_of_mul_nonneg_right hy hm
    rw [abs_of_pos (sub_pos.mpr (ht.trans_lt hp)), abs_of_nonpos ht, abs_of_pos hp]
    ring

/-- Crossing zero costs the starting magnitude and the overshoot. -/
theorem firstReversal_abs_sub {T : ℕ → ℝ} {x : ℕ} (h : FirstReversal T x) :
    |T x - T 0| = |T 0| + |T x| :=
  reversal_distance h (mul_self_nonneg _)

/-- The predecessor may be zero, in which case the entire step is overshoot. -/
theorem firstReversal_last_step_eq {T : ℕ → ℝ} {x : ℕ} (h : FirstReversal T x) :
    |T x - T (x-1)| = |T (x-1)| + |T x| := by
  apply reversal_distance h
  by_cases hx : x = 0
  · subst x
    exact mul_self_nonneg _
  exact (h.resolve_left (fun h₀ => hx h₀.2)).2 _ (by omega)

theorem firstReversal_overshoot_le {T : ℕ → ℝ} {x : ℕ} (h : FirstReversal T x) :
    |T x| ≤ |T x - T (x-1)| := by
  rw [firstReversal_last_step_eq h]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem firstReversal_jump_bound {T : ℕ → ℝ} {x : ℕ} (h : FirstReversal T x) :
    |T x - T 0| ≤ |T 0| + |T x - T (x-1)| := by
  rw [firstReversal_abs_sub h]
  exact add_le_add le_rfl (firstReversal_overshoot_le h)

/-- A unit shift crosses exactly one boundary per row. Rows of the
same original quotient t all see the jump at t+x. -/
theorem translateReading_step (m a r d e x : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (he : d < e) (hx : 1 ≤ x) (f : ℕ → ℝ) :
    translateReading m a r d e f x - translateReading m a r d e f (x-1) =
      ∑ t ∈ Ico (a*e) (m^2+1), boundaryWeight m a r d e (t+x) * bandDiff f (m^2) t := by
  unfold translateReading
  by_cases hab : a*e ≤ m^2+1
  · rw [← sum_sub_distrib, ← rows_to_bands (fun t => boundaryWeight m a r d e (t+x))
      f (m^2) _ _ (Nat.mul_pos ha (hd.trans he.le)) hab,
      Nat.div_eq_of_lt (Nat.lt_succ_self _)]
    refine sum_congr rfl fun j _ => ?_
    have hs := combinedWave_step m a r d e (m^2/j+(x-1)) ha hd he
    rw [Nat.add_assoc, Nat.sub_add_cancel hx] at hs
    rw [← sub_mul, hs]
  · simp [Nat.div_eq_of_lt (by omega : m^2 < a*e), Ico_eq_empty_of_le (le_of_not_ge hab)]

end PrimeGeometry.Layers
