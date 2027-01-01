module

public import ShiftCriterion

/-!
# A vanishing price on the target scale

The sum of the absolute errors tends to zero after normalizing by
m log² m. No lower bound on any individual reading is needed.
-/

public section

namespace PrimeGeometry.Layers

open Real Filter Topology

theorem shiftTotal_tendsto_zero :
    Tendsto (fun m : ℕ => shiftTotal m / (m * log (m:ℝ)^2)) atTop (𝓝 0) := by
  obtain ⟨D, hd, h⟩ := shiftTotal_saving
  have hK : Tendsto (fun m : ℕ => (overlapCut m:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun m : ℕ => log (m:ℝ)) (fun m => ?_)
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hl : log (m:ℝ) ≤ (overlapLevel m:ℝ) := by
      simpa [overlapLevel] using (Nat.lt_floor_add_one (log (m:ℝ))).le
    have hk : overlapLevel m ≤ overlapCut m := by unfold overlapCut overlapLevel; omega
    exact hl.trans (by exact_mod_cast hk)
  have hden : Tendsto (fun m : ℕ => 1+log (overlapCut m:ℝ)) atTop atTop :=
    tendsto_atTop_mono (f := fun m => log (overlapCut m:ℝ))
      (fun _ => le_add_of_nonneg_left zero_le_one) (tendsto_log_atTop.comp hK)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=D)).div_atTop hden) ?_ ?_
  · exact Eventually.of_forall fun m => div_nonneg (shiftTotal_nonneg m) (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hlog := Real.log_pos (by exact_mod_cast show 1 < m by omega : (1:ℝ)<m)
    have := log_natCast_nonneg (overlapCut m)
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (h m hm)

/-- Once m is at least K⁵ the cubic cutoff fits within the early region. -/
theorem shiftLimit_cube (m : ℕ) (hm : (overlapCut m)^5 ≤ m) :
    shiftLimit m = (overlapCut m)^3 := by
  apply min_eq_left
  rw [Nat.le_sqrt, show (overlapCut m)^3 * (overlapCut m)^3 =
    overlapCut m * (overlapCut m)^5 by ring]
  exact Nat.mul_le_mul_left _ hm

/-- The square root cap is temporary. -/
theorem shiftLimit_eventually :
    ∀ᶠ m : ℕ in atTop, shiftLimit m = (overlapCut m)^3 := by
  have hl : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hl.eventually (eventually_ge_atTop (720 * 15^5))]
    with m hm hlog
  apply shiftLimit_cube
  have h := log_natCast_nonneg m
  have he := pow_div_factorial_le_exp _ h 6
  rw [exp_log (by positivity)] at he
  norm_num [Nat.factorial] at he
  have hbound : (overlapCut m:ℝ)^5 ≤ m := by
    refine (pow_le_pow_left₀ (by positivity) (overlapCut_bound m hm) 5).trans ?_
    linarith only [he, mul_le_mul_of_nonneg_right hlog (pow_nonneg h 5)]
  exact_mod_cast hbound

/-- Relative to the old upper endpoint, the new one saves at least
four times the square of the overlap level for all sufficiently large m. -/
theorem window_eventually_shorter :
    ∀ᶠ m : ℕ in atTop, 4 * (overlapLevel m)^2 * (m^2 / shiftLimit m) ≤
      m^2 / (15 * overlapLevel m) := by
  filter_upwards [shiftLimit_eventually] with m hm
  have hl : 1 ≤ overlapLevel m := Nat.succ_pos _
  have h : 4 * overlapLevel m ≤ overlapCut m := by unfold overlapCut; omega
  have hk : 15 * overlapLevel m * (4 * (overlapLevel m)^2) ≤ shiftLimit m := by
    rw [hm]
    refine le_trans ?_ (Nat.pow_le_pow_left h 3)
    nlinarith [Nat.zero_le ((overlapLevel m)^3)]
  rw [Nat.le_div_iff_mul_le (by positivity), mul_comm _ (15 * overlapLevel m), ← mul_assoc]
  exact (Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le _ _)

end PrimeGeometry.Layers
