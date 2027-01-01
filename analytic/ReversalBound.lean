module

public import ReversalTail

/-!
# Estimating the boundary sum above a row cutoff

The contribution at step x from rows above m²/b uses exactly the
quotients ae through b−1. At a reversal, the last step bounds the
overshoot. A second estimate charges every step up to the reversal.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset Filter

/-- Signed part of a single step coming from the larger rows. -/
noncomputable def upperJump (m a r d e b x : ℕ) : ℝ :=
  ∑ t ∈ Ico (a*e) b, boundaryWeight m a r d e (t+x) * bandDiff thetaError (m^2) t

/-- The accumulated signed change on those same rows. -/
noncomputable def upperChange (m a r d e b x : ℕ) : ℝ :=
  ∑ y ∈ Ioc 0 x, upperJump m a r d e b y

/-- The error on cutting the last step off at b is at most the absolute
row cost on the other side of the cut. -/
theorem upperJump_error (m a r d e b x : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (he : d < e) (hb : a*e ≤ b) (hx : 1 ≤ x) :
    |translateReading m a r d e thetaError x - translateReading m a r d e thetaError (x-1)
      - upperJump m a r d e b x| ≤ stepRows m a r d e x (m^2/b) := by
  have hp : 1 ≤ a*e := Nat.mul_pos ha (hd.trans he.le)
  have hs : m^2/b ≤ m^2/(a*e) := Nat.div_le_div_left hb hp
  have hw (t : ℕ) : combinedWave m a r d e (t+x) - combinedWave m a r d e (t+(x-1)) =
      boundaryWeight m a r d e (t+x) := by
    have h := combinedWave_step m a r d e (t+(x-1)) ha hd he
    rwa [Nat.add_assoc, Nat.sub_add_cancel hx] at h
  rw [translateReading, translateReading, ← sum_sub_distrib, upperJump,
    ← rows_to_bands (fun t => boundaryWeight m a r d e (t+x)) thetaError (m^2) _ _ hp hb]
  simp only [← sub_mul, hw]
  rw [← sum_Ioc_consecutive _ (Nat.zero_le _) hs, add_sub_cancel_right]
  exact abs_sum_le_sum_abs _ _

theorem upperChange_error (m a r d e b x : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (he : d < e) (hb : a*e ≤ b) :
    |boundaryReading m a r d e thetaError x - upperChange m a r d e b x| ≤
      ∑ y ∈ Ioc 0 x, stepRows m a r d e y (m^2/b) := by
  rw [← translateReading_sub _ _ _ _ _ _ ha hd he, upperChange]
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), sum_Ioc_succ_top (Nat.zero_le _)]
    have h := upperJump_error m a r d e b (x+1) ha hd he hb (Nat.succ_pos _)
    rw [Nat.add_sub_cancel] at h
    convert (abs_add_le _ _).trans (add_le_add ih h) using 2
    ring

/-- Even if x is very large, the overshoot needs just the final jump. -/
theorem reversal_overshoot_upper (m a r d e b x : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (he : d < e) (hb : a*e ≤ b) (hx : 1 ≤ x)
    (hr : FirstReversal (translateReading m a r d e thetaError) x) :
    |boundaryReading m a r d e thetaError x| ≤
      |translateReading m a r d e thetaError 0| + |upperJump m a r d e b x| +
        stepRows m a r d e x (m^2/b) := by
  rw [← translateReading_sub _ _ _ _ _ _ ha hd he, add_assoc]
  refine (firstReversal_jump_bound hr).trans (add_le_add le_rfl ?_)
  have h := upperJump_error m a r d e b x ha hd he hb hx
  linarith only [abs_sub_abs_le_abs_sub
    (translateReading m a r d e thetaError x - translateReading m a r d e thetaError (x-1))
    (upperJump m a r d e b x), h]

end PrimeGeometry.Layers
