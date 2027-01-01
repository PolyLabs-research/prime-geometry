module

public import CombinedBarrier

/-!
# Absorbing logarithmic costs at the cubic cutoff

The elementary tangent bound x ≤ exp (x - 1), used at
x = (1 + log k) / 12, bounds the sixth power by an explicit
multiple of √k. Multiplying by √(k³) then costs at most k²
times the same constant.
-/

public section

namespace PrimeGeometry.Layers

open Real

/-- The cost of measuring the logarithm at the cubic cutoff. -/
theorem shift_logs (k : ℕ) (_hk : 1 ≤ k) :
    1 + log ((k:ℝ)^3) ≤ 3 * (1 + log (k:ℝ)) := by
  rw [log_pow]
  norm_num
  linarith

private theorem sixth_log_bound (x : ℝ) (hx : 1 ≤ x) :
    (1 + log x)^6 ≤ 12^6 * exp (-11/2) * √x := by
  have hp : 0 < x := by linarith
  have hl := log_nonneg hx
  let u := (1 + log x)/12
  have hu : u ≤ exp (u - 1) := by linarith only [add_one_le_exp (u - 1)]
  have he : (exp (u-1))^6 = exp (-11/2) * √x := by
    rw [← exp_nat_mul, show (↑(6:ℕ):ℝ) * (u-1) = -11/2 + log (√x) by
      rw [log_sqrt hp.le]
      unfold u
      norm_num
      ring, exp_add, exp_log (sqrt_pos_of_pos hp)]
  calc
    _ = 12^6 * u^6 := by unfold u; ring
    _ ≤ 12^6 * (exp (u-1))^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold u; positivity) hu 6) (by norm_num)
    _ = _ := by rw [he, mul_assoc]

/-- The sixth logarithmic power still fits the quadratic scale. -/
theorem shift_scale : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
    √((k:ℝ)^3) * (1 + log (k:ℝ))^6 ≤ C * (k:ℝ)^2 := by
  refine ⟨12^6 * exp (-11/2), by positivity, fun k hk => ?_⟩
  have hs : √((k:ℝ)^3) * √(k:ℝ) = (k:ℝ)^2 := by
    rw [← Real.sqrt_mul (by positivity), show (k:ℝ)^3 * k = ((k:ℝ)^2)^2 by ring,
      Real.sqrt_sq (by positivity)]
  refine (mul_le_mul_of_nonneg_left (sixth_log_bound k (by exact_mod_cast hk))
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_left_comm, hs]

end PrimeGeometry.Layers
