module

public import FirstInverse
public import FirstSample
public import FirstTheta
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Testing a single pair of adjacent intervals

Twice the first increment minus the second suffices. The equivalence
holds for the staircase, the prime counts on two scales and the simpler
error θ(n) - n. The bounds themselves remain open.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real

/-- A square-sampled weighted comparison recovers the whole estimate. -/
theorem first_pair_iff (f : ℕ → ℝ)
    (hl : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |f n| ≤ B * n)
    (hs : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |f (n+1) - f n| ≤ K * (log ((n:ℝ)+1)+1)) :
    FirstSquareBound f ↔ ScaleBound f := by
  have hd : (fun n => tilted f (4*n)) = firstTest f := by
    funext n
    simp [tilted, firstTest]
  rw [tilted_sampling f hs, tilted_four_iff f hs, hd, firstTest_iff f hl]

/-- Explicitly relate the new test to the original first pair. -/
theorem tilted_first (f : ℕ → ℝ) (N : ℕ) :
    tilted f N = contrast f N 1 + (f (N/4) - f (N/5)) := by
  unfold tilted contrast
  norm_num
  ring

/-- The prime-only test counts each prime just once in the interval containing it. -/
theorem first_theta_iff_RH : FirstSquareBound thetaError ↔ RiemannHypothesis :=
  (first_pair_iff _ theta_linear theta_steps).trans theta_scale_iff_RH

private theorem prime_linear : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |primeError n| ≤ B * n := by
  obtain ⟨B,hB,h⟩ := theta_linear
  refine ⟨3*B, by positivity, fun n => ?_⟩
  rw [primeError_eq]
  refine (abs_add_le _ _).trans ?_
  have hd := h (2*n)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hd
  linarith only [h n, hd]

private theorem prime_steps : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
    |primeError (n+1) - primeError n| ≤ K * (log ((n:ℝ)+1)+1) := by
  refine ⟨5, by norm_num, fun n => ?_⟩
  have ht := theta_step (2*n)
  have hu := theta_step (2*n+1)
  rw [Nat.cast_mul, Nat.cast_ofNat] at ht
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hu
  have hb : log (2*(n:ℝ)+1) ≤ log (2*(n:ℝ)+1+1) := log_le_log (by positivity) (by linarith)
  have hh : log (2*(n:ℝ)+1+1) ≤ log ((n:ℝ)+1)+1 := by
    rw [show 2*(n:ℝ)+1+1 = 2*(n+1:ℝ) by ring, log_mul (by norm_num) (by positivity)]
    linarith [log_two_lt_d9]
  rw [primeError_eq, primeError_eq, show 2*(n+1) = 2*n+1+1 by omega, abs_le]
  constructor <;> linarith only [abs_le.mp (theta_step n), abs_le.mp ht, abs_le.mp hu, hb, hh,
    log_nonneg (show (1:ℝ) ≤ n+1 by simp)]

/-- The same equivalence using the two prime sums from the previous block criterion. -/
theorem first_prime_iff_RH : FirstSquareBound primeError ↔ RiemannHypothesis :=
  (first_pair_iff _ prime_linear prime_steps).trans prime_scale_iff_RH

private theorem stair_linear : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |stairError n| ≤ B * n := by
  refine ⟨21, by norm_num, fun n => ?_⟩
  have h₁ := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) n)
  have h₂ := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) (2*n))
  have h := staircase_psi n
  have hl : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat]
    linarith [log_two_lt_d9]
  push_cast at h₂ h
  rw [stairError, abs_le]
  constructor <;> linarith [log_natCast_nonneg (stairLoss n), log_natCast_nonneg (stairPeriod n),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n), Nat.cast_nonneg (α := ℝ) n]

private theorem stair_steps : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
    |stairError (n+1) - stairError n| ≤ K * (log ((n:ℝ)+1)+1) := by
  refine ⟨3, by norm_num, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    norm_num [stairError_zero, stairError, show stairPeriod 1 = 1 by decide +kernel,
      show stairPeriod 0 = 1 by decide +kernel]
  have hu := stair_jump_log (show 2 ≤ n+1 by omega)
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, log_mul (by norm_num) (by positivity)] at hu
  have hl : log (stairPeriod n) ≤ log (stairPeriod (n+1)) := stairLog_mono (by omega)
  unfold stairError
  rw [Nat.cast_add, Nat.cast_one, abs_le]
  constructor <;> linarith [log_two_lt_d9, log_nonneg (show (1:ℝ) ≤ n+1 by simp)]

/-- One reweighted pair at each square height is enough for the LCM criterion. -/
theorem first_stair_iff_RH : FirstSquareBound stairError ↔ RiemannHypothesis :=
  (first_pair_iff _ stair_linear stair_steps).trans staircase_iff_RH

end PrimeGeometry.Layers
