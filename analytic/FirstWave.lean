module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Power waves and the first comparison

A wave annihilated by the continuous three-point formula has bounded
residual after integer rounding. Each endpoint costs at most max(1, ‖z‖).
-/

@[expose] public section

namespace PrimeGeometry.Layers

/-- The derivative of x ↦ x^z has norm at most ‖z‖ for x ≥ 1 and Re z ≤ 1. -/
theorem wave_lipschitz (z : ℂ) (hz : z.re ≤ 1) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ‖(x:ℂ)^z - (y:ℂ)^z‖ ≤ ‖z‖ * |x-y| := by
  by_cases h : z = 0
  · simp [h]
  rw [← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => (t:ℂ)^z) (f' := fun t : ℝ => z * (t:ℂ)^(z-1))
    ?_ ?_ (convex_Ici (1:ℝ)) hy hx
  · intro t ht
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_of_lt_of_le zero_lt_one ht)) h).hasDerivWithinAt
  · intro t ht
    have ht' : 1 ≤ t := ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < t),
      Complex.sub_re, Complex.one_re]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos ht' (by linarith))

private theorem wave_rounding_cost (z : ℂ) (hpos : 0 < z.re) (hz : z.re ≤ 1)
    (N d : ℕ) (hd : 0 < d) :
    ‖(↑(N/d : ℕ) : ℂ)^z - (↑((N:ℝ)/d) : ℂ)^z‖ ≤ max 1 ‖z‖ := by
  have hle : (N:ℝ) / d ≤ (↑(N/d : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity), add_mul, one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a := N) hd).le
  by_cases h : 1 ≤ N/d
  · have hi : (1:ℝ) ≤ ↑(N/d : ℕ) := by exact_mod_cast h
    have hdiff : |(↑(N/d : ℕ) : ℝ) - (N:ℝ)/d| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr Nat.cast_div_le)]
      linarith
    rw [← Complex.ofReal_natCast]
    exact (wave_lipschitz z hz hi (hi.trans Nat.cast_div_le)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hdiff).trans (le_max_right _ _))
  · have he : N/d = 0 := Nat.eq_zero_of_not_pos h
    rw [he, Nat.cast_zero, zero_add] at hle
    have hnz : z ≠ 0 := by intro hz'; simp [hz'] at hpos
    rw [he, Nat.cast_zero, Complex.zero_cpow hnz, zero_sub, norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_nonneg (by positivity) hpos.ne']
    exact (Real.rpow_le_one (by positivity) hle hpos.le).trans (le_max_left _ _)

/-- Without floors the three powers cancel at every dilation. -/
theorem wave_continuous (z : ℂ) (hroot : ((4/5:ℝ):ℂ)^z + ((4/3:ℝ):ℂ)^z = 2)
    {x : ℝ} (hx : 0 ≤ x) :
    2 * ((x/4:ℝ):ℂ)^z - ((x/5:ℝ):ℂ)^z - ((x/3:ℝ):ℂ)^z = 0 := by
  rw [show x / 5 = (4/5) * (x/4) by ring, show x / 3 = (4/3) * (x/4) by ring,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num)
    (by positivity), Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
  linear_combination ((x/4:ℝ):ℂ)^z * hroot.symm

/-- Each of the three terms has bounded rounding cost, with the central
one counted twice. The bound includes all small N and zero endpoints. -/
theorem wave_rounded (z : ℂ) (hpos : 1/2 < z.re) (hz : z.re < 1)
    (hroot : ((4/5:ℝ):ℂ)^z + ((4/3:ℝ):ℂ)^z = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ‖2 * (↑(N/4 : ℕ) : ℂ)^z - (↑(N/5 : ℕ) : ℂ)^z - (↑(N/3 : ℕ) : ℂ)^z‖ ≤ C := by
  refine ⟨4 * max 1 ‖z‖, by positivity, fun N => ?_⟩
  let δ (d : ℕ) := (↑(N/d : ℕ) : ℂ)^z - (↑((N:ℝ)/d) : ℂ)^z
  have hb (d : ℕ) (hd : 0 < d) : ‖δ d‖ ≤ max 1 ‖z‖ :=
    wave_rounding_cost z (by linarith) hz.le N d hd
  have he : 2 * (↑(N/4 : ℕ) : ℂ)^z - (↑(N/5 : ℕ) : ℂ)^z - (↑(N/3 : ℕ) : ℂ)^z =
      2 * δ 4 - δ 5 - δ 3 := by
    unfold δ
    norm_num only [Nat.cast_ofNat]
    linear_combination wave_continuous z hroot (Nat.cast_nonneg N)
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul, Complex.norm_two]
  linarith only [hb 4 (by decide), hb 5 (by decide), hb 3 (by decide)]

end PrimeGeometry.Layers
