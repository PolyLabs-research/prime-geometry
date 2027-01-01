module

public import StairError
public import VonKoch

/-!
# The staircase criterion for the Riemann hypothesis

The geometric input is the LCM of nonadjacent differences of squares.
No theorem about eventual periods of walks is needed here.
-/

@[expose] public section

open Real Filter Asymptotics

namespace PrimeGeometry.Layers

/-- Passing between the two-scale error and the geometric error costs
at most 6 times the square-root log-squared weight. -/
theorem staircase_iff_two_scale :
    ScaleBound (fun k => log (stairPeriod k) - 3 * k) ↔
      ScaleBound (fun k => (Chebyshev.psi k - k) +
        (Chebyshev.psi ↑(2*k : ℕ) - ↑(2*k : ℕ))) := by
  have hdiff (k : ℕ) (hk : 2 ≤ k) :
      |((Chebyshev.psi k - k) + (Chebyshev.psi ↑(2*k : ℕ) - ↑(2*k : ℕ))) -
        (log (stairPeriod k) - 3 * k)| ≤ 6 * (√(k : ℝ) * log (k : ℝ)^2) := by
    have he := staircase_psi k
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have ht := one_le_sqrt.mpr hk'
    have ha : (Chebyshev.psi k - k) + (Chebyshev.psi ↑(2*k : ℕ) - ↑(2*k : ℕ)) -
        (log (stairPeriod k) - 3 * k) = log (stairLoss k) := by
      push_cast at he ⊢
      linarith
    rw [ha, abs_of_nonneg (log_natCast_nonneg _)]
    exact (log_loss_le_log_sq hk).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) ht) (by norm_num))
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C + 6, by positivity, fun k hk => ?_⟩
    have ht := hdiff k hk
    linarith [(abs_sub_abs_le_abs_sub _ _).trans ht, h k hk]
  · rintro ⟨C, hC, h⟩
    refine ⟨C + 6, by positivity, fun k hk => ?_⟩
    have ht := hdiff k hk
    rw [abs_sub_comm] at ht
    linarith [(abs_sub_abs_le_abs_sub _ _).trans ht, h k hk]

/-- The staircase condition is exactly the integer Chebyshev condition. -/
theorem staircase_iff_psi :
    ScaleBound (fun k => log (stairPeriod k) - 3 * k) ↔
      ScaleBound (fun k => Chebyshev.psi k - k) :=
  staircase_iff_two_scale.trans psi_dyadic_iff

/-- A geometric reformulation, with a uniform constant for all heights k ≥ 2. -/
theorem staircase_iff_RH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 2 ≤ k →
      |log (stairPeriod k) - 3 * k| ≤ C * (√(k : ℝ) * log (k : ℝ)^2)) ↔
      RiemannHypothesis :=
  staircase_iff_psi.trans psi_scale_iff_RH

/-- The same equivalence in the standard asymptotic notation. -/
theorem staircase_isBigO_iff_RH :
    ((fun k : ℕ => log (stairPeriod k) - 3 * k) =O[atTop]
      (fun k => √(k : ℝ) * log (k : ℝ)^2)) ↔ RiemannHypothesis :=
  (scaleBound_iff_isBigO _).symm.trans staircase_iff_RH

end PrimeGeometry.Layers
