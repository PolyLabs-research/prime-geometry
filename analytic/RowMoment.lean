module

public import DirectCriterion

/-!
# Two moments of the truncated divisor weight

The staircase of floor quotients has slope given by the first moment.
The reciprocal sum then depends, up to one unit of error per divisor,
on this slope and one fixed logarithmic moment.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def rowSlope (D : ℕ) : ℝ := ∑ d ∈ Ioc 0 D, (μ d : ℝ) / d

noncomputable def rowMoment (D : ℕ) : ℝ :=
  (∑ d ∈ Ioc 0 D, (μ d : ℝ) / d * log (((D:ℝ)+1)/d)) - 1

private theorem row_cost (D : ℕ) (f : ℕ → ℝ) (h : ∀ d ∈ Ioc 0 D, |f d| ≤ 1) :
    |∑ d ∈ Ioc 0 D, (μ d : ℝ) * f d| ≤ D := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Ioc 0 D, (1:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_mul]
      have hμ : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans (h d hd)
    _ = _ := by simp

theorem row_slope_bound (D : ℕ) (hd : 1 ≤ D) : |rowSlope D| ≤ 2 := by
  have he : (∑ d ∈ Ioc 0 D, (μ d : ℝ) * ((D/d:ℕ):ℝ)) = 1 := by
    simpa using direct_invert D D (fun _ => 1) hd hd
  have h : |(D:ℝ) * rowSlope D - 1| ≤ D := by
    rw [← he, rowSlope, mul_sum, ← sum_sub_distrib]
    simp_rw [show ∀ d : ℕ, (D:ℝ) * ((μ d : ℝ)/d) - (μ d:ℝ) * ((D/d:ℕ):ℝ) =
        (μ d:ℝ) * ((D:ℝ)/d - ((D/d:ℕ):ℝ)) from fun d => by ring]
    refine row_cost D _ fun d hh => ?_
    have hp := (mem_Ioc.mp hh).1
    rw [abs_of_nonneg (sub_nonneg.mpr Nat.cast_div_le), sub_le_iff_le_add', div_le_iff₀ (by positivity),
      add_mul, one_mul]
    exact_mod_cast (Nat.lt_div_mul_add hp).le
  have hp : (1:ℝ) ≤ D := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < D)
  rw [← abs_of_pos (show (0:ℝ) < D by positivity), ← abs_mul, abs_le]
  rw [abs_le] at h
  constructor <;> linarith [abs_of_pos (show (0:ℝ) < D by positivity)]

/-- Use both bounds at the next integer to control the entire real cell. -/
theorem row_harmonic (n d : ℕ) (hd : 1 ≤ d) (hn : d ≤ n) :
    |(n:ℝ)/d * (harmonic (n/d) : ℝ) -
      (n:ℝ)/d * (log ((n:ℝ)/d) + eulerMascheroniConstant)| ≤ 1 := by
  let k := n/d
  let x := (n:ℝ)/d
  have hx : 0 < x := by unfold x; have : 1 ≤ n := hd.trans hn; positivity
  have hlo : (k:ℝ) ≤ x := Nat.cast_div_le
  have hhi : x < (k:ℝ)+1 := by
    rw [show x = (n:ℝ)/d from rfl, div_lt_iff₀ (by positivity), add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add hd
  have ha := eulerMascheroniSeq_lt_eulerMascheroniConstant k
  rw [eulerMascheroniSeq] at ha
  have hb := eulerMascheroniConstant_lt_eulerMascheroniSeq' (k+1)
  rw [eulerMascheroniSeq', ite_eq_right (Nat.succ_ne_zero _), harmonic_succ] at hb
  push_cast at hb
  change |x * (harmonic k:ℝ) - x * (log x + eulerMascheroniConstant)| ≤ 1
  rw [abs_le]
  constructor
  · have hl := log_le_log hx hhi.le
    have hm : x * ((k:ℝ)+1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact hhi.le
    have h : log x + eulerMascheroniConstant - (harmonic k:ℝ) ≤ ((k:ℝ)+1)⁻¹ := by
      linarith
    linarith only [mul_le_mul_of_nonneg_left h hx.le, hm]
  · have h := log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1)/x by positivity)
    rw [log_div (by positivity) hx.ne'] at h
    have hs : (harmonic k:ℝ) - (log x + eulerMascheroniConstant) ≤ ((k:ℝ)+1)/x - 1 :=
      by linarith
    have hh := mul_le_mul_of_nonneg_left hs hx.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne'] at hh
    linarith only [hh, hlo]

private theorem row_reciprocal (n d : ℕ) :
    ∑ j ∈ Ioc 0 (n/d), (n:ℝ)/↑(d*j) = (n:ℝ)/d * (harmonic (n/d):ℝ) := by
  have hs : Icc 1 (n/d) = Ioc 0 (n/d) := by ext; simp; omega
  rw [harmonic_eq_sum_Icc, hs, Rat.cast_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul, div_mul_eq_div_div]
  simp only [div_eq_mul_inv]

private theorem row_log_split (n D : ℕ) (hn : 1 ≤ n) :
    (n:ℝ) * (rowSlope D * (log ((n:ℝ)/((D:ℝ)+1)) + eulerMascheroniConstant)
      + rowMoment D) =
    (∑ d ∈ Ioc 0 D, (μ d:ℝ) * ((n:ℝ)/d *
      (log ((n:ℝ)/d) + eulerMascheroniConstant))) - n := by
  rw [rowSlope, rowMoment, ← add_sub_assoc, mul_sub, mul_one, sum_mul, ← sum_add_distrib, mul_sum]
  congr 1
  refine sum_congr rfl fun d h => ?_
  have hd := (mem_Ioc.mp h).1
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity)]
  ring

/-- The reciprocal weight is determined by a slope and moment fixed at
the cutoff. One unit per divisor covers all harmonic-number errors. -/
theorem row_inverse (n D : ℕ) (hd : 1 ≤ D) (hn : D ≤ n) :
    |(∑ k ∈ Ioc D n, directCoeff D k * ((n:ℝ)/k)) -
      (n:ℝ) * (rowSlope D * (log ((n:ℝ)/((D:ℝ)+1)) + eulerMascheroniConstant)
        + rowMoment D)| ≤ D := by
  have hi := direct_invert n D (fun k => (n:ℝ)/k) (hd.trans hn) hd
  simp only [row_reciprocal, Nat.cast_one, div_one] at hi
  rw [row_log_split n D (hd.trans hn), sub_sub_eq_add_sub, add_comm _ (n:ℝ), ← hi,
    ← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine row_cost D _ fun d h => ?_
  rw [mul_sub]
  exact row_harmonic n d (mem_Ioc.mp h).1 ((mem_Ioc.mp h).2.trans hn)

/-- At the cutoff itself the reciprocal sum is empty. -/
theorem row_moment_bound (D : ℕ) (hd : 1 ≤ D) : |rowMoment D| ≤ 5 := by
  have he := row_inverse D D hd le_rfl
  simp only [Ioc_self, sum_empty, zero_sub, abs_neg, abs_mul, Nat.abs_cast] at he
  have hh : |rowSlope D * (log ((D:ℝ)/((D:ℝ)+1)) + eulerMascheroniConstant)
      + rowMoment D| ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < D)
    rwa [mul_one]
  have harg : |log ((D:ℝ)/((D:ℝ)+1)) + eulerMascheroniConstant| ≤ 1 := by
    have h₁ : (1:ℝ) ≤ D := by exact_mod_cast hd
    have hl := log_le_sub_one_of_pos (show 0 < ((D:ℝ)+1)/D by positivity)
    have hu : ((D:ℝ)+1)/D ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hf := log_nonpos (show 0 ≤ (D:ℝ)/((D:ℝ)+1) by positivity)
      ((div_le_one (by positivity)).mpr (by linarith))
    rw [log_div (by positivity) (by positivity)] at hl hf ⊢
    rw [abs_le]
    constructor <;> linarith [one_half_lt_eulerMascheroniConstant,
      eulerMascheroniConstant_lt_two_thirds]
  have hp := (mul_le_of_le_one_right (abs_nonneg (rowSlope D)) harg).trans (row_slope_bound D hd)
  rw [← abs_mul] at hp
  rw [abs_le] at hh hp ⊢
  constructor <;> linarith

end PrimeGeometry.Layers
