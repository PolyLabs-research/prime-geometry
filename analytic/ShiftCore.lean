module

public import ShiftBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Summing the absolute cost of moving the early groups

Price each group separately, even those absent from the retained test.
The number of possible moves is logarithmic in K, not in the height.
The extra factor 1 + log K on the left of the final bound gives
a vanishing relative cost on the m log² m scale.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real

/-- The error is charged before any two groups can cancel. -/
noncomputable def shiftCharge (m a : ℕ) : ℝ :=
  if a < shiftLimit m then
    |bandTotal m a (2*a) thetaError - shiftedBand m a (shiftDepth m a) thetaError|
  else 0

noncomputable def shiftTotal (m : ℕ) : ℝ :=
  fullBlocks m (shiftCharge m) (15 * overlapLevel m)

private theorem shift_zero (m a : ℕ) (h : shiftLimit m ≤ a) :
    fullBlocks m (shiftCharge m) a = 0 := by
  rw [fullBlocks]
  split
  · rw [shiftCharge, ite_eq_right (not_lt.mpr h), shift_zero m (2*a) (by omega), zero_add]
  · rfl
termination_by m - a
decreasing_by omega

private theorem shift_sum (m a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 2*shiftLimit m)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ q, 1 ≤ q → shiftCharge m q ≤ B) :
    fullBlocks m (shiftCharge m) a ≤
      2 * B * (log ((2:ℝ) * shiftLimit m) - log (a:ℝ)) := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have hu : (a:ℝ) ≤ 2 * (shiftLimit m:ℝ) := by exact_mod_cast ha'
  have hz := mul_nonneg (by positivity : 0 ≤ 2*B)
    (sub_nonneg.mpr (log_le_log hp hu))
  by_cases hs : a < shiftLimit m
  · rw [fullBlocks]
    split
    · have ih := shift_sum m (2*a) (by omega) (by omega) hb h
      rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) hp.ne'] at ih
      have hl : 1 ≤ 2 * log 2 := by linarith [log_two_gt_d9]
      linarith only [mul_le_mul_of_nonneg_left hl hb, h a ha, ih]
    · exact hz
  · rw [shift_zero m a (le_of_not_gt hs)]
    exact hz
termination_by m-a
decreasing_by omega

/-- Explicit price before absorbing the logarithmic factors. -/
theorem shiftTotal_bound {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n : ℕ, |alt n thetaError| ≤ C * √(n:ℝ)) (m : ℕ) (hm : 1 ≤ m) :
    shiftTotal m ≤ 5832 * C * m * √((overlapCut m:ℝ)^3) *
      (1 + log (overlapCut m:ℝ))^5 := by
  have hk : 1 ≤ overlapCut m := by unfold overlapCut overlapLevel; omega
  have hp : 1 ≤ shiftLimit m := shiftLimit_pos m hm
  have hB := shiftPrice_nonneg hc m
  have hq (q : ℕ) (hq : 1 ≤ q) : shiftCharge m q ≤ shiftPrice C m := by
    rw [shiftCharge]
    split
    · exact shiftedBand_uniform hc h m q hm hq (by assumption)
    · exact hB
  have hL : 1 ≤ 15 * overlapLevel m := by unfold overlapLevel; omega
  have hl : log ((2:ℝ) * shiftLimit m) ≤ 3 * (1 + log (overlapCut m:ℝ)) := by
    have hP : (shiftLimit m:ℝ) ≤ (overlapCut m:ℝ)^3 := by
      exact_mod_cast (min_le_left ((overlapCut m)^3) (Nat.sqrt (overlapCut m * m)))
    rw [log_mul (by norm_num) (by positivity)]
    exact (add_le_add (by linarith [log_two_lt_d9] : log 2 ≤ 1)
      (log_le_log (by positivity) hP)).trans (shift_logs _ hk)
  calc
    _ ≤ 2 * shiftPrice C m * (3 * (1 + log (overlapCut m:ℝ))) := by
      unfold shiftTotal
      by_cases hs : 15 * overlapLevel m ≤ 2*shiftLimit m
      · refine (shift_sum m _ hL hs hB hq).trans ?_
        exact mul_le_mul_of_nonneg_left
          ((sub_le_self _ (log_natCast_nonneg _)).trans hl) (by positivity)
      · rw [shift_zero m _ (by omega)]
        have := log_natCast_nonneg (overlapCut m)
        positivity
    _ = _ := by unfold shiftPrice; ring

/-- The combined absolute error has a uniform logarithmic saving. -/
theorem shiftTotal_saving :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ, 2 ≤ m →
      shiftTotal m * (1 + log (overlapCut m:ℝ)) ≤ D * (m * log (m:ℝ)^2) := by
  obtain ⟨C,hc,h⟩ := alt_theta_root
  obtain ⟨A,ha,hs⟩ := shift_scale
  refine ⟨5832*C*A*225, by positivity, fun m hm => ?_⟩
  have hk : 1 ≤ overlapCut m := by unfold overlapCut overlapLevel; omega
  have hl := log_natCast_nonneg (overlapCut m)
  refine (mul_le_mul_of_nonneg_right (shiftTotal_bound hc h m (by omega))
    (by positivity : 0 ≤ 1 + log (overlapCut m:ℝ))).trans ?_
  calc
    _ = 5832 * C * m * (√((overlapCut m:ℝ)^3) *
        (1 + log (overlapCut m:ℝ))^6) := by ring
    _ ≤ 5832 * C * m * (A * (overlapCut m:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (hs _ hk) (by positivity)
    _ ≤ 5832 * C * m * (A * (15 * log (m:ℝ))^2) := by
      gcongr
      exact overlapCut_bound m hm
    _ = _ := by ring

end PrimeGeometry.Layers
