module

public import StripLoss
public import AlternatingBound
public import AlternatingPsi
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Transferring the factorial identity to the square differences -/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset

private theorem sum_quot_half (n : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0) :
    ∑ d ∈ Ioc 0 n, f (n / d / 2) =
    ∑ d ∈ Ioc 0 (n/2), f ((n/2) / d) := by
  have hd (d : ℕ) : n/d/2 = n/2/d := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d 2]
  simp_rw [hd]
  symm
  apply sum_subset
  · intro d hm
    simp only [mem_Ioc] at hm ⊢
    omega
  · intro d hm hn
    simp only [mem_Ioc] at hm hn
    rw [Nat.div_eq_of_lt (by omega : n/2 < d), hf]

theorem alt_half (n : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0) :
    alt (2*n) (fun j => f (j/2)) = alt n f := by
  rw [alt, alt, sum_quot_half _ _ hf, Nat.mul_div_cancel_left _ (by decide),
    sum_quot_half _ _ hf]

theorem alt_sub (n : ℕ) (f g : ℕ → ℝ) :
    alt n (fun j => f j - g j) = alt n f - alt n g := by
  simp only [alt, sum_sub_distrib]
  ring

theorem alt_const_mul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    alt n (fun j => c * f j) = c * alt n f := by
  simp only [alt, ← mul_sum]
  ring

/-- At odd quotients the second prime-power count has one final row
that is absent from the doubled half-height. -/
noncomputable def quotientCorrection (j : ℕ) : ℝ :=
  log (stairLoss (j/2)) + (Chebyshev.psi j - Chebyshev.psi ↑(2*(j/2) : ℕ))

private theorem psi_round (j : ℕ) :
    0 ≤ Chebyshev.psi j - Chebyshev.psi ↑(2*(j/2) : ℕ) ∧
    Chebyshev.psi j - Chebyshev.psi ↑(2*(j/2) : ℕ) ≤ log (j : ℝ) := by
  have h : j = 2*(j/2) ∨ j = 2*(j/2)+1 := by omega
  rcases h with h|h
  · rw [← h, sub_self]
    exact ⟨le_rfl, log_natCast_nonneg _⟩
  · generalize 2*(j/2) = x at h ⊢
    rw [h]
    simp only [Chebyshev.psi, Nat.floor_natCast, sum_Ioc_succ_top (Nat.zero_le x),
      add_sub_cancel_left]
    exact ⟨ArithmeticFunction.vonMangoldt_nonneg, ArithmeticFunction.vonMangoldt_le_log⟩

/-- The correction is small uniformly over the full range of quotients. -/
theorem quotientCorrection_bound {j n : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (hle : j ≤ 2*n) :
    |quotientCorrection j| ≤ 3 * log (2*(n : ℝ))^2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hh := log_le_log (by norm_num) (show (2:ℝ)^2 ≤ 2*n by linarith)
  rw [log_pow, Nat.cast_ofNat] at hh
  have h₁ : 1 ≤ log (2*(n : ℝ)) := by linarith [log_two_gt_d9]
  have hlog := log_le_log (show 0 < (j : ℝ) by positivity)
    (show (j : ℝ) ≤ 2*n by exact_mod_cast hle)
  have hl : log (stairLoss (j/2)) ≤ 2 * log (2*(n : ℝ))^2 := by
    by_cases h : 2 ≤ j/2
    · have hu := log_loss_mul_log_two h
      have hm : (↑(j/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show j/2 ≤ n by omega)
      have hh' : (2 : ℝ) ≤ ↑(j/2 : ℕ) := by exact_mod_cast h
      have hd := pow_le_pow_left₀ (log_nonneg (by linarith : 1 ≤ 2* (↑(j/2 : ℕ) : ℝ)))
        (log_le_log (by linarith) (by linarith : 2*(↑(j/2 : ℕ) : ℝ) ≤ 2*n)) 2
      nlinarith only [hu, hd, log_natCast_nonneg (stairLoss (j/2)), log_two_gt_d9]
    · rcases (show j/2 = 0 ∨ j/2 = 1 by omega) with h0 | h1
      · rw [h0, show stairLoss 0 = 1 by decide +kernel]
        simp; positivity
      · rw [h1, show stairLoss 1 = 2 by decide +kernel, Nat.cast_ofNat]
        nlinarith [log_two_lt_d9]
  obtain ⟨hp, hu⟩ := psi_round j
  unfold quotientCorrection
  rw [abs_of_nonneg (add_nonneg (log_natCast_nonneg _) hp)]
  nlinarith only [h₁, hlog, hl, hu]

/-- Transfer the two prime sums exactly, including the odd rounding term. -/
theorem alt_stair_identity (n : ℕ) :
    alt n stairError =
      alt n (fun j => Chebyshev.psi j) + alt (2*n) (fun j => Chebyshev.psi j) -
      alt (2*n) quotientCorrection - 3 * alt n (fun j => (j : ℝ)) := by
  have he : (fun j : ℕ => stairError (j/2)) =
      fun j => (Chebyshev.psi ↑(j/2 : ℕ) - (quotientCorrection j - Chebyshev.psi j)) -
               3 * (↑(j/2 : ℕ) : ℝ) := by
    funext j
    rw [stairError_eq]
    unfold primeDeviation quotientCorrection
    ring
  rw [← alt_half n stairError stairError_zero, he, alt_sub, alt_sub, alt_sub, alt_const_mul]
  rw [alt_half n (fun j => Chebyshev.psi j) (by simp [Chebyshev.psi_zero]),
    alt_half n (fun j => (j : ℝ)) (by simp)]
  ring

end PrimeGeometry.Layers
