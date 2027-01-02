module

public import RowCentre

/-!
# Paying for both corrections

The original area and the two log factorials have the same main term.
The error is uniform for all endpoints above twice the first spacing.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

theorem row_area (n D : ℕ) (hd : 1 ≤ D) (hn : D ≤ n) :
    |directArea n D -
      n * (rowSlope D * (log ((n:ℝ)/((D:ℝ)+1)) - 1) + rowMoment D)| ≤
        3 * ((D:ℝ)+1) := by
  have he : directArea n D = (∑ k ∈ Ioc D n, directCoeff D k * ((n:ℝ)/k)) -
      directPrefix D n * (1 + eulerMascheroniConstant) := by
    simp only [directArea, directPrefix, mul_sub, sum_sub_distrib, sum_mul]
  have hg : |1 + eulerMascheroniConstant| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [one_half_lt_eulerMascheroniConstant,
      eulerMascheroniConstant_lt_two_thirds]
  have h₀ := row_inverse n D hd hn
  have h₁ := mul_le_mul (row_prefix_linear D n hd) hg (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₁
  rw [he]
  rw [abs_le] at h₀ h₁ ⊢
  constructor <;> linarith only [h₀,h₁]

theorem row_cost_bound (n D : ℕ) (hd : 1 ≤ D) (hn : 2*(D+1) ≤ n) :
    |directTail n D - rowSum n D| ≤ 131 * ((D:ℝ)+1) * (1 + log (n:ℝ)) := by
  have hf (a : ℝ) (d : ℕ) (hp : 1 ≤ d) (hu : d ≤ n) :
      |a * (log (((n/d).factorial : ℕ) : ℝ) - (n:ℝ)/d * (log ((n:ℝ)/d) - 1))| ≤
        |a| * (4 + log (n:ℝ)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (row_factorial_bound n d hp hu) (abs_nonneg _)
  have h₁ := hf (rowFirst D) (D+1) (by omega) (by omega)
  have h₂ := hf (rowSecond D) (2*(D+1)) (by omega) hn
  have h₃ := row_area n D hd (by omega)
  have hl := log_natCast_nonneg n
  have hp : 1 ≤ n := by omega
  have he := row_log_cancel D n (by positivity)
  have hc := mul_le_mul_of_nonneg_right (row_coefficients D hd)
    (show 0 ≤ 4 + log (n:ℝ) by positivity)
  push_cast at h₁ h₂
  rw [row_exact]
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,hc,he,
    mul_nonneg (show (0:ℝ) ≤ D+1 by positivity) hl]

/-- Even with absolute values we can now pay for any initial interval
of logarithmic length. -/
theorem row_initial (n D H : ℕ) (hd : 1 ≤ D) :
    (∑ j ∈ Ioc 0 H, |vonMangoldt j * rowCentred D (n/j)|) ≤
      198 * ((D:ℝ)+1) * H := by
  calc
    _ ≤ ∑ j ∈ Ioc 0 H, vonMangoldt j * (33 * ((D:ℝ)+1)) := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_mul_of_nonneg_left (row_centred_bound D _ hd) vonMangoldt_nonneg
    _ = Chebyshev.psi H * (33 * ((D:ℝ)+1)) := by
      rw [← sum_mul,Chebyshev.psi,Nat.floor_natCast]
    _ ≤ (6 * H) * (33 * ((D:ℝ)+1)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
      push_cast
      linarith [log_two_lt_d9]
    _ = _ := by ring

end PrimeGeometry.Layers
