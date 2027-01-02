module

public import RowBlocks

/-!
# Two spacings remove two moments

With h = D+1, the first correction is a multiple of ⌊t/h⌋.
Subtracting twice the step at spacing 2h from the one at h
gives a zero-slope correction with a nonzero logarithmic moment.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real
open ArithmeticFunction (vonMangoldt)

noncomputable def rowFirst (D : ℕ) : ℝ :=
  ((D:ℝ)+1) * (rowSlope D + rowMoment D / log 2)

noncomputable def rowSecond (D : ℕ) : ℝ :=
  -(2 * ((D:ℝ)+1)) * (rowMoment D / log 2)

noncomputable def rowCentred (D t : ℕ) : ℝ :=
  directPrefix D t - rowFirst D * (↑(t/(D+1)) : ℝ) -
    rowSecond D * (↑(t/(2*(D+1))) : ℝ)

noncomputable def rowSum (n D : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 (n/(D+1)), vonMangoldt j * rowCentred D (n/j)

theorem row_coefficients (D : ℕ) (hd : 1 ≤ D) :
    |rowFirst D| + |rowSecond D| ≤ 32 * ((D:ℝ)+1) := by
  have hh : |rowMoment D / log 2| ≤ 10 := by
    have hl : 1/2 < log 2 := by linarith [log_two_gt_d9]
    rw [abs_div,abs_of_pos (show 0 < log 2 by linarith), div_le_iff₀ (by linarith)]
    linarith [row_moment_bound D hd]
  have ha := (abs_add_le (rowSlope D) (rowMoment D / log 2)).trans
    (add_le_add (row_slope_bound D hd) hh)
  rw [rowFirst,rowSecond,abs_mul,abs_mul,abs_neg,
    abs_of_pos (by positivity : 0 < (D:ℝ)+1),abs_of_pos (by positivity : 0 < 2*((D:ℝ)+1))]
  linarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (D:ℝ)+1),
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (D:ℝ)+1)]

theorem row_linear_cancel (D : ℕ) (x : ℝ) :
    rowFirst D * (x/((D:ℝ)+1)) + rowSecond D * (x/(2*((D:ℝ)+1))) = x * rowSlope D := by
  unfold rowFirst rowSecond
  have hl : 0 < log 2 := by linarith [log_two_gt_d9]
  field_simp
  ring

theorem row_log_cancel (D : ℕ) (x : ℝ) (hx : 0 < x) :
    rowFirst D * (x/((D:ℝ)+1) * (log (x/((D:ℝ)+1)) - 1)) +
    rowSecond D * (x/(2*((D:ℝ)+1)) * (log (x/(2*((D:ℝ)+1))) - 1)) =
      x * (rowSlope D * (log (x/((D:ℝ)+1)) - 1) + rowMoment D) := by
  have hl : 0 < log 2 := by linarith [log_two_gt_d9]
  rw [show x/(2*((D:ℝ)+1)) = x/((D:ℝ)+1)/2 from by rw [mul_comm, div_mul_eq_div_div],
    log_div (by positivity : x/((D:ℝ)+1) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  unfold rowFirst rowSecond
  field_simp
  ring

theorem row_centred_bound (D t : ℕ) (hd : 1 ≤ D) :
    |rowCentred D t| ≤ 33 * ((D:ℝ)+1) := by
  have hv (a : ℝ) (d : ℕ) (hp : 1 ≤ d) :
      |a * ((↑(t/d):ℝ) - (t:ℝ)/d)| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (row_floor t d hp)
  have h₁ := hv (rowFirst D) (D+1) (by omega)
  have h₂ := hv (rowSecond D) (2*(D+1)) (by omega)
  have h₀ := row_prefix_linear D t hd
  push_cast at h₁ h₂
  rw [abs_le] at h₀ h₁ h₂
  unfold rowCentred
  rw [abs_le]
  constructor <;> linarith only [h₀,h₁,h₂,row_coefficients D hd,row_linear_cancel D t]

theorem row_exact (n D : ℕ) :
    directTail n D - rowSum n D =
      rowFirst D * log (((n/(D+1)).factorial : ℕ) : ℝ) +
      rowSecond D * log (((n/(2*(D+1))).factorial : ℕ) : ℝ) - directArea n D := by
  have h (a : ℝ) (d : ℕ) (hd : D+1 ≤ d) :
      (∑ j ∈ Ioc 0 (n/(D+1)), vonMangoldt j * (a * (↑(n/j/d):ℝ))) =
        a * log (((n/d).factorial : ℕ) : ℝ) := by
    rw [← row_factorial n d (n/(D+1)) (Nat.div_le_div_left hd (by omega)), mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [direct_rows, rowSum]
  simp only [rowCentred, mul_sub, sum_sub_distrib]
  rw [h _ _ le_rfl,h _ _ (show D+1 ≤ 2*(D+1) by omega)]
  ring

end PrimeGeometry.Layers
