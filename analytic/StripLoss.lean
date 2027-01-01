module

public import StripDefs
public import StairError

/-!
# Endpoint cancellation for intervals of square strips

Use the exact correction to separate the two prime-power sums. No matter
how many strips we include, only the two boundary corrections survive.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real

/-- Signed deviation of the logarithmic staircase from the line. -/
noncomputable def stairError (k : ℕ) : ℝ := log (stairPeriod k) - 3*k

theorem stairError_zero : stairError 0 = 0 := by
  simp [stairError, show stairPeriod 0 = 1 by decide +kernel]

theorem stripChange_eq (m : ℕ) :
    stripChange m = stairError ((m+1)^2) - stairError (m^2) := by
  unfold stripChange stairError
  push_cast
  ring

theorem sum_stripChange {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Ico a b, stripChange m = stairError (b^2) - stairError (a^2) := by
  simp_rw [stripChange_eq]
  exact sum_Ico_sub (fun m => stairError (m^2)) hab

/-- The discrepancy on the two ordinary scales, centred by their lengths. -/
noncomputable def primeDeviation (j : ℕ) : ℝ :=
  Chebyshev.psi j + Chebyshev.psi ↑(2*j : ℕ) - 3*j

theorem stairError_eq (k : ℕ) :
    stairError k = primeDeviation k - log (stairLoss k) := by
  unfold stairError primeDeviation
  linarith [staircase_psi k]

theorem sum_stripChange_exact {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Ico a b, stripChange m =
      primeDeviation (b^2) - primeDeviation (a^2) +
      (log (stairLoss (a^2)) - log (stairLoss (b^2))) := by
  rw [sum_stripChange hab, stairError_eq, stairError_eq]
  ring

/-- The error in an entire interval of strips costs at most one
endpoint bound, because the corrections have the same sign. -/
theorem sum_stripChange_error {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    |(∑ m ∈ Ico a b, stripChange m) -
      (primeDeviation (b^2) - primeDeviation (a^2))| ≤ 12 * log (b : ℝ)^2 := by
  have h₁ := log_loss_le_log_sq_large (by nlinarith : 8 ≤ a^2)
  have h₂ := log_loss_le_log_sq_large (by nlinarith : 8 ≤ b^2)
  rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at h₁ h₂
  have hlog : log (a : ℝ) ≤ log (b : ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast hab)
  rw [sum_stripChange_exact hab, add_sub_cancel_left, abs_sub_le_iff]
  have hs := pow_le_pow_left₀ (log_natCast_nonneg a) hlog 2
  constructor <;> linarith [log_natCast_nonneg (stairLoss (a^2)),
    log_natCast_nonneg (stairLoss (b^2))]

end PrimeGeometry.Layers
