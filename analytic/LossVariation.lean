module

public import GapVariation
public import StairError

/-!
# Contribution of the staircase correction on one block

At the three quotient endpoints the logarithm of the correction is
at most 24 log² m. The absolute coefficients of a contrast sum to four.
A block starting at R has at most R terms.
-/

public section

namespace PrimeGeometry.Layers

open Real Finset

private lemma loss_at_quotient {m d : ℕ} (hm : 4 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m+1) :
    |log (stairLoss (m^2/d))| ≤ 24 * log (m:ℝ)^2 := by
  have hk : 2 ≤ m^2/d := (Nat.le_div_iff_mul_le hd).mpr (by nlinarith)
  have hk' : (2:ℝ) ≤ (↑(m^2/d : ℕ) : ℝ) := by exact_mod_cast hk
  have hl := log_le_log (by linarith : 0 < (↑(m^2/d : ℕ) : ℝ))
    (show (↑(m^2/d : ℕ) : ℝ) ≤ (m:ℝ)^2 by exact_mod_cast Nat.div_le_self _ _)
  rw [log_pow] at hl
  rw [abs_of_nonneg (log_natCast_nonneg _)]
  refine (log_loss_le_log_sq hk).trans ?_
  have hs := pow_le_pow_left₀ (log_natCast_nonneg _) hl 2
  norm_num at hs
  linarith

/-- The loss in a single contrast is at most four endpoint bounds. -/
theorem loss_contrast_step {m r : ℕ} (hr : 1 ≤ r) (hm : 4*r ≤ m) :
    |contrast (fun k => log (stairLoss k)) (m^2) r| ≤ 96 * log (m:ℝ)^2 := by
  have hm' : 4 ≤ m := by omega
  have ha := loss_at_quotient (d := 4*r-1) hm' (by omega) (by omega)
  have hb := loss_at_quotient (d := 4*r) hm' (by omega) (by omega)
  have hc := loss_at_quotient (d := 4*r+1) hm' (by omega) (by omega)
  unfold contrast
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha, abs_le.mp hb, abs_le.mp hc]

/-- The cutoff on the block start absorbs the entire logarithmic cost. -/
theorem loss_contrast_bound {m R : ℕ} (hR : 1 ≤ R)
    (hcut : (R:ℝ) * log (m:ℝ)^2 < m) :
    ∑ r ∈ blockIndices m R, |contrast (fun k => log (stairLoss k)) (m^2) r| ≤ 96 * (m:ℝ) := by
  have hsub : blockIndices m R ⊆ Ico R (2*R) :=
    fun _ hr => mem_Ico.mpr (mem_filter.mp hr).2
  have hc : (blockIndices m R).card ≤ R := by
    have := card_le_card hsub
    rw [Nat.card_Ico] at this
    omega
  calc
    _ ≤ ∑ _r ∈ blockIndices m R, 96 * log (m:ℝ)^2 := by
      refine sum_le_sum fun r hr => loss_contrast_step (hR.trans (mem_filter.mp hr).2.1) ?_
      have := (mem_Ioc.mp (mem_filter.mp hr).1).2
      omega
    _ ≤ R * (96 * log (m:ℝ)^2) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ _ := by linarith

end PrimeGeometry.Layers
