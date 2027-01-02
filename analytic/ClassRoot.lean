module

public import ClassMass

/-!
# Square-root cost of the endpoints below the cut

Multiply by the width first. Each reciprocal square root is then
bounded by twice the increase of the square root over one step.
-/

public section

namespace PrimeGeometry.Layers

open Finset Real

private theorem root_steps (u t : ℕ) (hu : 1 ≤ u) :
    (∑ q ∈ Ioc 0 t, 1 / √(↑(u*q) : ℝ)) * u ≤ 2 * √(↑(u*t) : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le t), add_mul]
    have step : 1 / √(↑(u*(t+1)) : ℝ) * u ≤
        2 * (√(↑(u*(t+1)) : ℝ) - √(↑(u*t) : ℝ)) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have h : (↑(u*(t+1)) : ℝ) = (↑(u*t) : ℝ) + u := by
        rw [Nat.mul_succ, Nat.cast_add]
      nlinarith only [h, sq_sqrt (Nat.cast_nonneg (α := ℝ) (u*(t+1))),
        sq_sqrt (Nat.cast_nonneg (α := ℝ) (u*t)),
        sq_nonneg (√(↑(u*(t+1)) : ℝ) - √(↑(u*t) : ℝ))]
    linarith only [ih, step]

/-- The common endpoint and the doubled interior endpoints together
cost at most six times the square root of the cut divided by the width. -/
theorem class_root_sum (A u : ℕ) (hu : 1 ≤ u) (hA : 1 ≤ A) (hu' : u ≤ 2*A) :
    (1:ℝ) / √(A:ℝ) + 2 * (∑ q ∈ Ioc 0 ((A-1)/u), 1 / √(↑(u*q) : ℝ)) ≤
      6 * √(A:ℝ) / (u:ℝ) := by
  have edge : (1:ℝ) / √(A:ℝ) * u ≤ 2 * √(A:ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_assoc,
      mul_self_sqrt (Nat.cast_nonneg A)]
    exact_mod_cast hu'
  have ht : u*((A-1)/u) ≤ A :=
    (Nat.mul_div_le (A-1) u).trans (Nat.sub_le A 1)
  have interior := (root_steps u ((A-1)/u) hu).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr ht)) (by norm_num))
  rw [le_div_iff₀ (by positivity), add_mul, mul_assoc]
  linarith only [edge, interior]

end PrimeGeometry.Layers
