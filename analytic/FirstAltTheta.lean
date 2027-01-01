module

public import FirstTheta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Alternating quotient sums of the prime error

The higher prime powers form a nondecreasing function. The alternating
sum uses only its increments at odd quotients and so costs at most the
total increase. This removes all powers beyond primes at square-root cost.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset

/-- For a monotone sequence starting at zero, the selected increments
and their complement are both nonnegative. -/
theorem alt_mono_bound {f : ℕ → ℝ} (hf : Monotone f) (h₀ : f 0 = 0) (n : ℕ) :
    |alt n f| ≤ f n := by
  have hd (j : ℕ) : 0 ≤ f j - f (j-1) := sub_nonneg.mpr (hf (Nat.sub_le _ _))
  have hl : 0 ≤ alt n f := by
    rw [alt_rows f h₀]
    exact sum_nonneg fun j _ => ite_nonneg (hd j) le_rfl
  rw [abs_of_nonneg hl]
  exact (le_add_of_nonneg_right
    (sum_nonneg fun j _ => ite_nonneg (hd j) le_rfl)).trans_eq (alt_rows_complement f h₀ n).symm

/-- Removing the nonprime powers costs at most their entire log weight. -/
theorem alt_power_gap (n : ℕ) :
    |alt n (fun j => Chebyshev.psi j - Chebyshev.theta j)| ≤
       Chebyshev.psi n - Chebyshev.theta n := by
  apply alt_mono_bound (f := fun j => Chebyshev.psi j - Chebyshev.theta j)
  · intro a b hab
    simp only [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right hab))
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  · simp [Chebyshev.psi_zero, Chebyshev.theta_zero]

/-- Both main terms are n log 2. The remaining costs are at most
log(n+1), the square-root error of the alternating integer quotients,
and the total log weight of higher prime powers. -/
theorem alt_theta_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |alt n thetaError| ≤ C * (√(n:ℝ) + 1) := by
  obtain ⟨A,hA⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have ha : 0 ≤ A := by simpa [Chebyshev.psi_one, Chebyshev.theta_one] using hA 1
  refine ⟨A+6, by positivity, fun n => ?_⟩
  by_cases hn : 1 ≤ n
  · have hs : (n.sqrt:ℝ) ≤ √(n:ℝ) :=
      (le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' n)
    have hr : √((n:ℝ)+1) ≤ √(n:ℝ)+1 := by
      apply (sqrt_le_iff).mpr
      exact ⟨by positivity, by nlinarith [sq_sqrt (Nat.cast_nonneg n), sqrt_nonneg (n:ℝ)]⟩
    have hl := log_le_rpow_div (show 0 ≤ (n:ℝ)+1 by positivity) (show (0:ℝ) < 1/2 by norm_num)
    rw [← sqrt_eq_rpow] at hl
    have hg := (alt_power_gap n).trans (hA n)
    rw [alt_sub n (fun j => Chebyshev.psi j) (fun j => Chebyshev.theta j)] at hg
    change |alt n (fun j => Chebyshev.theta j - (j:ℝ))| ≤ _
    rw [alt_sub n (fun j => Chebyshev.theta j) (fun j => (j:ℝ)), abs_le]
    constructor <;> linarith only [ha, hs, hr, hl, abs_le.mp hg, abs_le.mp (alt_psi_bound n),
      abs_le.mp (alt_linear_bound hn)]
  · have h : n = 0 := by omega
    simp [h, alt]
    positivity

end PrimeGeometry.Layers
