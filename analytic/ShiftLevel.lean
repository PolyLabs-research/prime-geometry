module

public import ShiftLimit

/-!
# Binary levels at which the first group is shifted

Large binary levels are already available from the unshifted obstruction.
The ninth term of the exponential series ensures m dominates L⁸ on a
sufficiently late part of this sequence. There the first group is
complete, is retained and lies strictly below the cubic cutoff.
-/

public section

namespace PrimeGeometry.Layers

open Real Filter Finset

/-- Binary levels occur at heights exceeding any fixed multiple of L⁸. -/
theorem large_shift_level (D : ℝ) :
    ∃ m t : ℕ, overlapLevel m = 2^(t+1) ∧ D * (overlapLevel m:ℝ)^8 < m := by
  have hl : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (hl.eventually (eventually_gt_atTop (max 1 (362880 * 256 * D))))
  obtain ⟨m,t,ht,hm⟩ := large_dyadic_level ((M:ℝ)+1)
  have h1 : (1:ℝ) ≤ overlapLevel m := by exact_mod_cast (Nat.succ_pos _ : 1 ≤ overlapLevel m)
  have hm' : (M:ℝ)+1 < m :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1 (n := 4))).trans_lt hm
  have hm'' : M + 1 < m := by exact_mod_cast hm'
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨hx,hd⟩ := max_lt_iff.mp (hM m (by omega))
  refine ⟨m,t,ht,?_⟩
  by_cases hD : 0 ≤ D
  · have hf : (overlapLevel m:ℝ) ≤ 2 * log (m:ℝ) := by
      unfold overlapLevel
      push_cast
      linarith only [hx, Nat.floor_le (log_natCast_nonneg m)]
    have he := pow_div_factorial_le_exp _ (log_natCast_nonneg m) 9
    rw [exp_log (by positivity)] at he
    norm_num [Nat.factorial] at he
    have hp : 0 < log (m:ℝ) := zero_lt_one.trans hx
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hf 8) hD) ?_
    linarith only [he, mul_lt_mul_of_pos_right hd (pow_pos hp 8)]
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hD)
      (by positivity)) (by positivity)

private theorem shift_cost_one (k : ℕ) (hk : 1 ≤ k) : 1 ≤ totalCost k := by
  have h : removalWeight 1 = 1 := by rw [removalWeight, ite_eq_right (by decide : ¬1 < 1)]
  unfold totalCost
  simpa only [h, abs_one] using single_le_sum
    (f := fun r => |removalWeight r|) (fun _ _ => abs_nonneg _)
    (mem_Ioc.mpr ⟨Nat.zero_lt_one, hk⟩ : 1 ∈ Ioc 0 k)

/-- At this scale the first complete group is retained and shifted. -/
theorem shift_retained (m : ℕ) (h : 1000000 * (overlapLevel m)^8 < m) :
    8 ≤ m ∧ 2 * (15 * overlapLevel m) ≤ m ∧
    15 * overlapLevel m < shiftLimit m ∧
    (↑(15 * overlapLevel m) : ℝ) * (overlapCut m:ℝ)^2 < (m:ℝ) * totalCost (overlapCut m) := by
  have hl : 1 ≤ overlapLevel m := Nat.succ_pos _
  have hlo : 4 * overlapLevel m ≤ overlapCut m := by unfold overlapCut; omega
  have hhi : overlapCut m ≤ 5 * overlapLevel m := Nat.sub_le _ _
  have h1 := pow_le_pow_right₀ hl (by decide : 1 ≤ 3)
  rw [pow_one] at h1
  have h3 := pow_le_pow_right₀ hl (by decide : 3 ≤ 8)
  have h5 := pow_le_pow_right₀ hl (by decide : 5 ≤ 8)
  have hk : (overlapCut m)^5 ≤ m := by
    refine (Nat.pow_le_pow_left hhi 5).trans ?_
    rw [mul_pow]
    omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [shiftLimit_cube m hk]
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hlo 3)
    rw [mul_pow]
    omega
  · refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) m)
      (shift_cost_one _ (by omega)))
    have ht : (15 * overlapLevel m) * (overlapCut m)^2 < m := by
      calc
        _ ≤ (15 * overlapLevel m) * (5 * overlapLevel m)^2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi 2)
        _ = 375 * (overlapLevel m)^3 := by ring
        _ < _ := by omega
    exact_mod_cast ht

end PrimeGeometry.Layers
