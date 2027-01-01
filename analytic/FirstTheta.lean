module

public import PrimeBlocks
public import VonKoch
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The one-scale and two-scale prime errors

The higher prime powers contribute O(√n). A dyadic inversion then
recovers the one-scale estimate from the sum at n and 2n.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset

noncomputable def thetaError (n : ℕ) : ℝ := Chebyshev.theta n - n

/-- The elementary Chebyshev bound gives linear growth everywhere. -/
theorem theta_linear :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |thetaError n| ≤ B * n := by
  have hl : 0 ≤ log 4 := log_nonneg (by norm_num)
  refine ⟨log 4 + 1, by positivity, fun n => ?_⟩
  have hn := Nat.cast_nonneg (α := ℝ) n
  unfold thetaError
  rw [abs_le]
  constructor <;> linarith [Chebyshev.theta_nonneg n, Chebyshev.theta_le_log4_mul_x hn,
    mul_nonneg hl hn]

/-- At each integer a prime contributes its logarithm and a composite contributes zero. -/
theorem theta_step (n : ℕ) :
    |thetaError (n+1) - thetaError n| ≤ log ((n:ℝ)+1) + 1 := by
  have hl := log_natCast_nonneg (n+1)
  simp only [thetaError, Chebyshev.theta, Nat.floor_natCast, sum_filter,
    sum_Ioc_succ_top (Nat.zero_le n)]
  push_cast at hl ⊢
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

theorem theta_steps :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      |thetaError (n+1) - thetaError n| ≤ K * (log ((n:ℝ)+1) + 1) :=
  ⟨1, zero_le_one, fun n => by simpa only [one_mul] using theta_step n⟩

/-- The higher prime powers fit inside the square-root log-squared allowance. -/
theorem theta_scale_iff_RH : ScaleBound thetaError ↔ RiemannHypothesis := by
  obtain ⟨A,hA⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have ha : 0 ≤ A := by simpa [Chebyshev.psi_one, Chebyshev.theta_one] using hA 1
  have hd (n : ℕ) (hn : 2 ≤ n) :
      |(Chebyshev.psi n - n) - thetaError n| ≤ 4*A * (√(n:ℝ) * log (n:ℝ)^2) := by
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 1/2 ≤ log (n:ℝ) := by linarith [log_two_gt_d9, log_le_log (by norm_num) hn']
    have hs : 1 ≤ 4 * log (n:ℝ)^2 := by nlinarith
    rw [thetaError, sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _))]
    linarith only [hA n, mul_le_mul_of_nonneg_left hs (show 0 ≤ A * √(n:ℝ) by positivity)]
  rw [← psi_scale_iff_RH]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C+4*A, by positivity, fun n hn => ?_⟩
    linarith [(abs_sub_abs_le_abs_sub _ _).trans (hd n hn), h n hn]
  · rintro ⟨C,hC,h⟩
    refine ⟨C+4*A, by positivity, fun n hn => ?_⟩
    have ht := hd n hn
    rw [abs_sub_comm] at ht
    linarith [(abs_sub_abs_le_abs_sub _ _).trans ht, h n hn]

theorem primeError_eq (n : ℕ) : primeError n = thetaError n + thetaError (2*n) := by
  unfold primeError thetaError
  push_cast
  ring

/-- The same criterion at the two scales used by the staircase. -/
theorem prime_scale_iff_RH : ScaleBound primeError ↔ RiemannHypothesis := by
  have he : primeError = fun n => thetaError n + thetaError (2*n) := funext primeError_eq
  rw [he, dyadic_iff thetaError (fun n _ => theta_step n), theta_scale_iff_RH]

end PrimeGeometry.Layers
