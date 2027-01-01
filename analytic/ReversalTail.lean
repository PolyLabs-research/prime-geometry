module

public import ReversalCount
public import ReversalScale

/-!
# The small rows in a unit translation

The count controls each dilated sign separately. Combining endpoints
before summing the removal coefficients introduces two harmonic sums.
This bound holds at every offset, including one chosen from the primes.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real Filter

/-- Absolute charge for one step, after combining the weights at each row. -/
noncomputable def stepRows (m a r d e x n : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 n,
    |boundaryWeight m a r d e (m^2/j+x) * (thetaError j - thetaError (j-1))|

noncomputable def stepAllowance (m a r : ℕ) : ℝ :=
  (12 * removalHarm (overlapCut m) * removalHarm r + 2) *
    (21 * (m:ℝ) * (1 + log (↑(2*a*r) : ℝ)) * (1 + log (m:ℝ)))

/-- Count just the multiples of u in the support of the row sum. -/
theorem dilatedSign_count (m u x n : ℕ) :
    (∑ j ∈ Ioc 0 n, |dilatedSign u (m^2/j+x) * (thetaError j - thetaError (j-1))|) ≤
      (((Ioc 0 n).filter fun j => u ∣ m^2/j+x).card:ℝ) * (1 + log (n:ℝ)) := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hj
  rw [abs_mul, dilatedSign]
  split_ifs
  · rw [abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h := theta_step (j-1)
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hl] at h
    rw [add_comm]
    exact h.trans (add_le_add_left (log_le_log (by positivity) (by exact_mod_cast hr)) _)
  · simp

theorem stepRows_root (m a r d e x : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (hm : (2*a*r)^5 ≤ m) :
    stepRows m a r d e x m ≤ stepAllowance m a r := by
  have hlo := log_natCast_nonneg m
  have hhi := log_natCast_nonneg (2*a*r)
  unfold stepRows stepAllowance
  apply boundaryWeight_mass m a r d e ha hl hd he hg _ (fun j => m^2/j+x)
    (fun j => thetaError j - thetaError (j-1)) (by positivity)
  intro u hu hu'
  refine (dilatedSign_count m u x m).trans ?_
  rw [le_div_iff₀ (by positivity), mul_comm _ (u:ℝ), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (quotientHits_bound m u x hu ((Nat.pow_le_pow_left hu' 5).trans hm)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (log_le_log (by positivity)
      (Nat.cast_le.mpr hu')) _) (by positivity))

/-- The bound on the first m rows is uniform in the translate x. -/
theorem stepRows_root_saving :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      let a := 15 * overlapLevel m
      let r := shiftDepth m a
      ∀ d e x : ℕ, 1 ≤ d → d < e → e ≤ 2*r →
        stepRows m a r d e x m * √(overlapCut m:ℝ) ≤ C * (m * log (m:ℝ)^2) := by
  obtain ⟨C,hc,h⟩ := reversal_scale
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with m hm
  intro a r d e x hd he hg
  have ha : 1 ≤ 15*overlapLevel m := by unfold overlapLevel; omega
  exact (mul_le_mul_of_nonneg_right (stepRows_root m _ _ d e x ha (by omega) hd he hg hm.1)
    (Real.sqrt_nonneg _)).trans hm.2

end PrimeGeometry.Layers
