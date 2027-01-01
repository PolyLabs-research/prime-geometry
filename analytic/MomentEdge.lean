module

public import BandWidth
public import StairJump
public import MomentDyadic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The block estimate for short intervals

Within a block the largest weighted change is bounded using the width
of one pair. The total absolute change is bounded separately by the
variation of the staircase and the line across the whole block.
-/

public section

namespace PrimeGeometry.Layers

open Finset Real

/-- Each centred increment up to height m² has size at most 4 log m. -/
theorem stair_step_le {m j : ℕ} (hm : 4 ≤ m) (hj : 2 ≤ j) (hu : j ≤ m^2) :
    |stairError j - stairError (j-1)| ≤ 4 * log (m : ℝ) := by
  have hlog := log_le_log (by norm_num) (show (2:ℝ)^2 ≤ m by exact_mod_cast hm)
  rw [log_pow, Nat.cast_ofNat] at hlog
  have lower : log (stairPeriod (j-1)) ≤ log (stairPeriod j) :=
    stairLog_mono (by omega)
  have upper := stair_jump_log hj
  have hz : (j:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hu
  have he := log_le_log (show (0:ℝ) < 2*j by positivity) (mul_le_mul_of_nonneg_left hz
    (show (0:ℝ) ≤ 2 by norm_num))
  rw [log_mul (y := (m:ℝ)^2) (by norm_num) (by positivity), log_pow, Nat.cast_ofNat] at he
  unfold stairError
  rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one, abs_le]
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

private theorem stair_interval_le {m a b : ℕ} (hm : 4 ≤ m) (ha : 1 ≤ a)
    (hab : a ≤ b) (hb : b ≤ m^2) :
    |stairError b - stairError a| ≤ 4 * log (m : ℝ) * (b - (a:ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hs := stair_step_le hm (by omega : 2 ≤ b+1) hb
    rw [Nat.add_sub_cancel] at hs
    have hu := abs_sub_le (stairError (b+1)) (stairError b) (stairError a)
    rw [Nat.cast_add, Nat.cast_one]
    linarith [ih (by omega)]

/-- One paired difference, including the rounding of all three endpoints. -/
theorem bandPair_width_bound {m r : ℕ} (hr : 1 ≤ r) (hm : 4*r ≤ m) :
    (r:ℝ)^2 * |bandPair (m^2) r| ≤ 4/5 * (m:ℝ)^2 * log (m:ℝ) := by
  have hm' : 4 ≤ m := by omega
  obtain ⟨ha, hab, hbc, hc⟩ := band_endpoints hr hm
  have h₁ := stair_interval_le hm' ha hab (hbc.trans hc)
  have h₂ := stair_interval_le hm' (ha.trans hab) hbc hc
  have hp : |bandPair (m^2) r| ≤ 4 * log (m:ℝ) *
      ((↑(m^2/(4*r-1) : ℕ) : ℝ) - (↑(m^2/(4*r+1) : ℕ) : ℝ)) := by
    unfold bandPair
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂]
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (r:ℝ)),
    mul_le_mul_of_nonneg_left (band_width hr hm) (log_natCast_nonneg m)]

/-- Absolute variation on any subset of the retained tail. -/
theorem index_mass_bound {m R : ℕ} {s : Finset ℕ} (hR : 1 ≤ R)
    (hs : ∀ r ∈ s, R ≤ r ∧ 4*r ≤ m) :
    (R:ℝ) * (∑ r ∈ s, |bandPair (m^2) r|) ≤ 7 * (m:ℝ)^2 := by
  by_cases h : s.Nonempty
  · obtain ⟨j, hj⟩ := h
    have hj' := hs j hj
    have hsq := Nat.le_self_pow (by decide : 2 ≠ 0) m
    have hsub : s ⊆ Ioc (R-1) (m^2) := by
      intro r hr
      have := hs r hr
      exact mem_Ioc.mpr (by omega)
    have ht := (sum_le_sum_of_subset_of_nonneg hsub
      (fun r _ _ => abs_nonneg (bandPair (m^2) r))).trans (band_tail (by omega : R-1 ≤ m^2))
    have hd : 3*R * (m^2/(4*(R-1)+3)) ≤ m^2 :=
      (Nat.mul_le_mul_right _ (by omega : 3*R ≤ 4*(R-1)+3)).trans (Nat.mul_div_le _ _)
    have hd' : 3*(R:ℝ) * ↑(m^2/(4*(R-1)+3) : ℕ) ≤ (m:ℝ)^2 := by exact_mod_cast hd
    linarith only [hd', mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) R)]
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty, mul_zero]
    positivity

/-- An elementary bound for any subset of the retained pairs with r ≥ R.
In particular, it covers an entire tail, no matter how many blocks it spans. -/
theorem index_moment_bound {m R : ℕ} {s : Finset ℕ} (hR : 1 ≤ R)
    (hs : ∀ r ∈ s, R ≤ r ∧ 4*r ≤ m) :
    (R:ℝ)^2 * (∑ r ∈ s, r * bandPair (m^2) r ^ 2) ≤
      28/5 * (m:ℝ)^4 * log (m:ℝ) := by
  calc
    _ ≤ (4/5 * (m:ℝ)^2 * log (m:ℝ)) * (R * ∑ r ∈ s, |bandPair (m^2) r|) := by
      simp only [mul_sum]
      apply sum_le_sum
      intro r hr
      obtain ⟨hle,hu⟩ := hs r hr
      have h₁ : (R:ℝ) * r ≤ (r:ℝ)^2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
      have h₂ := (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans
        (bandPair_width_bound (hR.trans hle) hu)
      have h₃ := mul_le_mul_of_nonneg_right h₂
        (show 0 ≤ (R:ℝ) * |bandPair (m^2) r| by positivity)
      rw [← sq_abs (bandPair (m^2) r)]
      linarith only [h₃]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (index_mass_bound hR hs)
        (show 0 ≤ 4/5 * (m:ℝ)^2 * log (m:ℝ) by positivity)]

theorem blockMoment_width_bound {m R : ℕ} (hR : 1 ≤ R) :
    (R:ℝ)^2 * blockMoment m R ≤ 28/5 * (m:ℝ)^4 * log (m:ℝ) := by
  apply index_moment_bound hR
  intro r hr
  have h := mem_filter.mp hr
  have := (mem_Ioc.mp h.1).2
  exact ⟨h.2.1, by omega⟩

/-- At the scale of the last few blocks the desired estimate is unconditional. -/
theorem blockMoment_edge {m R : ℕ} (hR : 1 ≤ R)
    (h : (m:ℝ)^2 ≤ 16 * (R:ℝ)^2 * log (m:ℝ)) :
    blockMoment m R ≤ 448/5 * ((m:ℝ)^2 * log (m:ℝ)^2) := by
  apply le_of_mul_le_mul_left _ (show 0 < (R:ℝ)^2 by positivity)
  refine (blockMoment_width_bound hR).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ 28/5 * (m:ℝ)^2 * log (m:ℝ) by positivity)]

/-- The entire tail from m/log m fits in the second moment budget. -/
theorem late_moment_le (m : ℕ) :
    ∑ r ∈ Ioc 0 (m/4) with (m:ℝ) ≤ ((r:ℕ):ℝ) * log (m:ℝ), r * bandPair (m^2) r ^ 2 ≤
      28/5 * ((m:ℝ)^2 * log (m:ℝ)^3) := by
  let s := (Ioc 0 (m/4)).filter fun r => (m:ℝ) ≤ ((r:ℕ):ℝ) * log (m:ℝ)
  change ∑ r ∈ s, r * bandPair (m^2) r ^ 2 ≤ _
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    have ha := mem_filter.mp (show a ∈ s from s.min'_mem hs)
    have ha₀ : 1 ≤ a := Nat.succ_le_of_lt (mem_Ioc.mp ha.1).1
    have hsub : ∀ r ∈ s, a ≤ r ∧ 4*r ≤ m := by
      intro r hr
      have := (mem_Ioc.mp (mem_filter.mp hr).1).2
      exact ⟨s.min'_le _ hr, by omega⟩
    apply le_of_mul_le_mul_left _ (show 0 < (a:ℝ)^2 by positivity)
    refine (index_moment_bound ha₀ hsub).trans ?_
    have hcut := pow_le_pow_left₀ (Nat.cast_nonneg m) ha.2 2
    linarith only [mul_le_mul_of_nonneg_left hcut
      (show 0 ≤ 28/5 * (m:ℝ)^2 * log (m:ℝ) by positivity)]
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    positivity

end PrimeGeometry.Layers
