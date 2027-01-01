module

public import Dyadic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SchoenfeldRH.Converse.PsiBigO
import SchoenfeldRH.LargeRH

/-!
# The square-root error criterion on the integers

The step function ψ is constant between consecutive integers. Passing
to real arguments costs less than one in the error, and the finitely
many integers below an asymptotic threshold change only the constant.

The two analytic inputs are the conditional large-argument Schoenfeld
bound and the converse for every positive ε from rh-prime-error,
both provided by the SchoenfeldRH package.
-/

@[expose] public section

open Filter Asymptotics Real

namespace PrimeGeometry

/-- A positive weight from index two onwards lets us absorb any finite prefix. -/
theorem scaleBound_iff_isBigO (f : ℕ → ℝ) :
    ScaleBound f ↔ f =O[atTop] fun n => √(n : ℝ) * log (n : ℝ) ^ 2 := by
  constructor
  · rintro ⟨C, _, h⟩
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ √(n : ℝ) * log (n : ℝ) ^ 2)]
    exact h n hn
  · intro h
    obtain ⟨C, hC, h⟩ := h.exists_nonneg
    obtain ⟨N, hN⟩ := eventually_atTop.mp h.bound
    let ratio (n : ℕ) := |f n| / (√(n : ℝ) * log (n : ℝ) ^ 2)
    obtain ⟨D, hD⟩ := ((Set.finite_Iic N).image ratio).bddAbove
    refine ⟨max C D, le_max_of_le_left hC, fun n hn => ?_⟩
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hw : 0 < √(n : ℝ) * log (n : ℝ) ^ 2 := by
      have := log_pos hn'
      positivity
    rcases le_total N n with hge | hle
    · have hc := hN n hge
      simp only [Real.norm_eq_abs, abs_of_pos hw] at hc
      exact hc.trans (mul_le_mul_of_nonneg_right (le_max_left C D) hw.le)
    · exact (div_le_iff₀ hw).mp
        ((hD (Set.mem_image_of_mem ratio (Set.mem_Iic.mpr hle))).trans (le_max_right C D))

/-- The integer bound and the usual real-variable asymptotic statement agree. -/
theorem psi_scale_iff_isBigO :
    ScaleBound (fun n => Chebyshev.psi n - n) ↔
      (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x => √x * log x ^ 2 := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine IsBigO.of_bound (C + 1) ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (exp 1)] with x hx hx'
    have hx₁ : 1 ≤ x := by linarith
    have hfloor₂ : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    have hfloor₁ : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (show 1 ≤ ⌊x⌋₊ by omega)
    have hfloor := Nat.floor_le (show 0 ≤ x by linarith)
    have hlog : 1 ≤ log x := (le_log_iff_exp_le (by linarith)).mpr hx'
    have hw : 1 ≤ √x * log x ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_sqrt.mpr hx₁) (one_le_pow₀ hlog)
    have hm : √(⌊x⌋₊ : ℝ) * log (⌊x⌋₊ : ℝ) ^ 2 ≤ √x * log x ^ 2 :=
      mul_le_mul (sqrt_le_sqrt hfloor)
        (pow_le_pow_left₀ (log_nonneg hfloor₁) (log_le_log (by linarith) hfloor) 2)
        (sq_nonneg _) (sqrt_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ √x * log x ^ 2),
      Chebyshev.psi_eq_psi_coe_floor x]
    calc
      _ ≤ |Chebyshev.psi ⌊x⌋₊ - (⌊x⌋₊ : ℝ)| + |(⌊x⌋₊ : ℝ) - x| := abs_sub_le _ _ _
      _ ≤ C * (√x * log x ^ 2) + 1 := by
        refine add_le_add ((h _ hfloor₂).trans (mul_le_mul_of_nonneg_left hm hC)) ?_
        rw [abs_of_nonpos (sub_nonpos.mpr hfloor)]
        linarith [Nat.lt_floor_add_one x]
      _ ≤ _ := by linarith
  · intro h
    exact (scaleBound_iff_isBigO _).mpr (h.comp_tendsto tendsto_natCast_atTop_atTop)

private theorem psi_power_bound
    (h : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x => √x * log x ^ 2)
    (ε : ℝ) (hε : 0 < ε) :
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x => x ^ (1 / 2 + ε) := by
  have hlog : (fun x : ℝ => log x ^ 2) =O[atTop] fun x => x ^ ε := by
    simpa only [Real.rpow_two] using (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hε).isBigO
  refine (h.trans ((isBigO_refl Real.sqrt atTop).mul hlog)).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_add hx, Real.sqrt_eq_rpow]

/-- Von Koch's criterion in the form used for staircase heights. -/
theorem psi_scale_iff_RH :
    ScaleBound (fun n => Chebyshev.psi n - n) ↔ RiemannHypothesis := by
  rw [psi_scale_iff_isBigO]
  constructor
  · exact fun h => riemannHypothesis_of_chebyshev_psi_sub_isBigO (psi_power_bound h)
  · intro hRH
    refine IsBigO.of_bound (8 * Real.pi)⁻¹ ?_
    filter_upwards [eventually_ge_atTop (30000 : ℝ)] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ √x * log x ^ 2),
      ← div_eq_inv_mul]
    exact (SchoenfeldRH.schoenfeld_large_of_RH hRH x hx).le

end PrimeGeometry
