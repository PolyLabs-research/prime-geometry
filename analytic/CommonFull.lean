module

public import UpperWeights

/-!
# A run of shifts on the entire reading

Extend the quotient window through m² to include every original row.
A shift of the starting position by u negates the full run at width u,
independently of how many steps the run contains.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- The contribution of width u to the change from offset b to b+x. -/
noncomputable def fullRun (m a r d e x u b : ℕ) : ℝ :=
  mergedWidth m a r d e u * ∑ y ∈ Ioc 0 x,
    upperAtom (bandDiff thetaError (m^2)) (a*e) (m^2+1) u (b+y)

/-- Moving the starting offset by one width negates every jump in the run. -/
theorem fullRun_flip (m a r d e x u b : ℕ) (ha : 1 ≤ a) (he : 1 ≤ e) (hu : 1 ≤ u) :
    fullRun m a r d e x u (b+u) = - fullRun m a r d e x u b := by
  unfold fullRun upperAtom
  rw [← mul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun t ht => ?_
  have ht' := (Nat.mul_pos ha he).trans_le (mem_Ico.mp ht).1
  rw [show t+(b+u+y) = t+u+(b+y) by omega, dilatedSign_shift u t (b+y) ht' hu, neg_mul]

private theorem full_step_sum (m a r d e x b : ℕ) (ha : 1 ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hm : a*e ≤ m^2+1) :
    (∑ y ∈ Ioc 0 x, upperJump m a r d e (m^2+1) (b+y)) =
      translateReading m a r d e thetaError (b+x) - translateReading m a r d e thetaError b := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), ih, ← Nat.add_assoc]
    have hs := upperJump_error m a r d e (m^2+1) (b+x+1) ha hd he hm (Nat.succ_pos _)
    rw [Nat.add_sub_cancel, Nat.div_eq_of_lt (Nat.lt_succ_self _), stepRows, Ioc_self,
      sum_empty, abs_nonpos_iff, sub_eq_zero] at hs
    rw [← hs]
    ring

/-- All the width contributions sum to the exact change of the original reading. -/
theorem fullRun_sum (m a r d e x b : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (hm : a*e ≤ m^2+1) :
    (∑ u ∈ Ioc 0 (2*a*r), fullRun m a r d e x u b) =
      translateReading m a r d e thetaError (b+x) - translateReading m a r d e thetaError b := by
  rw [← full_step_sum m a r d e x b ha hd he hm]
  simp_rw [upperJump_widths]
  rw [widthForm_sum, widthForm_merged m a r d e ha hl hd he hg]
  rfl

end PrimeGeometry.Layers
