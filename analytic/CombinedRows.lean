module

public import CombinedGroup
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Taking absolute values at individual rows loses the prime cancellation

At every row j ≥ 8 the prime logarithm increment is either zero or at
least two. Subtracting the unit main term therefore leaves magnitude at
least one in both cases. On a whole band this yields a lower bound in
terms of its geometric weight alone.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real

/-- The cost if absolute values are taken before summing even one band. -/
noncomputable def absoluteRows (m q : ℕ) : ℝ :=
  ∑ j ∈ Ioc (m^2/(q+1)) (m^2/q), |bandWeight m q * (thetaError j - thetaError (j-1))|

/-- Both the prime and the composite cases cost at least one from row eight. -/
theorem theta_step_lower (j : ℕ) (hj : 8 ≤ j) :
    1 ≤ |thetaError j - thetaError (j-1)| := by
  obtain _ | n := j
  · omega
  have hl : 2 ≤ log ((n:ℝ)+1) := by
    have h : (2:ℝ)^3 ≤ (n:ℝ)+1 := by norm_num; exact_mod_cast hj
    have hh := log_le_log (by norm_num) h
    rw [log_pow] at hh
    norm_num at hh
    linarith only [log_two_gt_d9, hh]
  rw [Nat.add_sub_cancel]
  simp only [thetaError, Chebyshev.theta, Nat.floor_natCast, sum_filter,
    sum_Ioc_succ_top (Nat.zero_le n)]
  push_cast
  rw [le_abs]
  split_ifs
  · left; linarith
  · right; linarith

/-- The band has length at least m²/(4q²) whenever 1 ≤ q ≤ m/2. -/
theorem bandLength_lower (m q : ℕ) (hq : 1 ≤ q) (h : 2*q ≤ m) :
    (m:ℝ)^2 ≤ 4 * (q:ℝ)^2 * bandLength m q := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hp : 0 < (q:ℝ) := by positivity
  have hs : 4 * (q:ℝ)^2 ≤ (m:ℝ)^2 := by
    have h' : 2 * (q:ℝ) ≤ m := by exact_mod_cast h
    nlinarith only [sq_le_sq₀ (by positivity : 0 ≤ 2 * (q:ℝ))
      (Nat.cast_nonneg (α := ℝ) m) |>.mpr h']
  have hl : (m:ℝ)^2 / (2 * (q:ℝ)^2) ≤
      (m:ℝ)^2 / q - (m:ℝ)^2 / ((q:ℝ)+1) := by
    calc
      _ ≤ (m:ℝ)^2 / ((q:ℝ) * (q+1)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith
      _ = _ := by field_simp; ring
  have hu : (m:ℝ)^2 ≤ (bandLength m q + 1) * (2 * (q:ℝ)^2) := by
    rw [← div_le_iff₀ (by positivity)]
    linarith only [hl, abs_le.mp (bandLength_rounding m q hq)]
  linarith only [hs,hu]

/-- The absolute row cost is at least the absolute weight times the number of rows. -/
theorem absoluteRows_length (m q : ℕ) (hq : 1 ≤ q) (hm : 8 ≤ m) (h : 2*q ≤ m) :
    |bandWeight m q| * bandLength m q ≤ absoluteRows m q := by
  have hb : m ≤ m^2/(q+1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), sq]
    exact Nat.mul_le_mul_left m (by omega)
  have hu : m^2/(q+1) ≤ m^2/q := Nat.div_le_div_left (Nat.le_succ _) hq
  calc
    _ = ∑ _j ∈ Ioc (m^2/(q+1)) (m^2/q), |bandWeight m q| := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hu, mul_comm, bandLength, bandDiff]
    _ ≤ _ := by
      unfold absoluteRows
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _)
        (theta_step_lower j (hm.trans (hb.trans (mem_Ioc.mp hj).1.le)))

/-- A single nonzero band already forces a large cost if each row
is charged separately. No estimate on prime frequencies enters. -/
theorem absoluteRows_lower (m q : ℕ) (hq : 1 ≤ q) (hm : 8 ≤ m) (h : 2*q ≤ m) :
    |bandWeight m q| * (m:ℝ)^2 ≤ 4 * (q:ℝ)^2 * absoluteRows m q := by
  refine (mul_le_mul_of_nonneg_left (bandLength_lower m q hq h)
    (abs_nonneg (bandWeight m q))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (absoluteRows_length m q hq hm h) (by positivity)

end PrimeGeometry.Layers
