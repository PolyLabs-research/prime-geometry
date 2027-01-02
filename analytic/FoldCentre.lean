module

public import FoldMoment
public import FoldColumns

/-!
# Matching the odd-column area with odd multiples

Take H = 2D+1. Both corrections use odd spacings, H and 3H.
They preserve the jumps at odd positions only.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset
open ArithmeticFunction (vonMangoldt)

noncomputable def foldFirst (D : ℕ) := foldA (D*2+1) (foldSlope D) (foldMoment D)
noncomputable def foldSecond (D : ℕ) := foldB (D*2+1) (foldMoment D)

noncomputable def foldWeight (D t : ℕ) : ℝ :=
  foldPrefix D t - foldFirst D * foldStep (D*2+1) t -
    foldSecond D * foldStep (3*(D*2+1)) t

noncomputable def foldSum (n D : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 (n/(D+1)), vonMangoldt j * foldWeight D (n/j)

theorem fold_coefficient_cost (D : ℕ) (hd : 1 ≤ D) :
    |foldFirst D| + |foldSecond D| ≤ 492 * ((D:ℝ)+1) := by
  refine (fold_coefficients (D*2+1) _ _ (fold_slope_bound D hd) (fold_moment_bound D hd)).trans ?_
  push_cast
  linarith

theorem fold_weight_bound (D t : ℕ) (hd : 1 ≤ D) :
    |foldWeight D t| ≤ 986 * ((D:ℝ)+1) := by
  have hv (a : ℝ) (d : ℕ) (hp : 1 ≤ d) :
      |a * (foldStep d t - (t:ℝ)/(2*d))| ≤ |a| * 2 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (fold_step_bound d t hp) (abs_nonneg _)
  have h₁ := hv (foldFirst D) (D*2+1) (by omega)
  have h₂ := hv (foldSecond D) (3*(D*2+1)) (by omega)
  have h₀ := fold_prefix_bound D t hd
  have he := fold_linear_cancel (D*2+1) t (foldSlope D) (foldMoment D) (by omega)
  change foldFirst D * _ + foldSecond D * _ = _ at he
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₂
  rw [abs_le] at h₀ h₁ h₂
  rw [foldWeight,abs_le]
  constructor <;> linarith only [h₀,h₁,h₂,fold_coefficient_cost D hd,he]

theorem fold_exact (n D : ℕ) :
    foldTail n D - foldSum n D =
      foldFirst D * foldLog n (D*2+1) +
      foldSecond D * foldLog n (3*(D*2+1)) - foldArea n D := by
  have h (a : ℝ) (d : ℕ) (hd : D+1 ≤ d) :
      (∑ j ∈ Ioc 0 (n/(D+1)), vonMangoldt j * (a * foldStep d (n/j))) =
        a * foldLog n d := by
    rw [← fold_step_exact n (n/(D+1)) d (by omega) (Nat.div_le_div_left hd (by omega)), mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [fold_rows, foldSum]
  simp only [foldWeight, foldPrefix, mul_sub, sum_sub_distrib]
  rw [h _ _ (show D+1 ≤ D*2+1 by omega),h _ _ (show D+1 ≤ 3*(D*2+1) by omega)]
  ring

end PrimeGeometry.Layers
