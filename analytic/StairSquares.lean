module

public import StairCriterion
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Checking only square heights

Monotonicity of the logarithm of the staircase LCM bounds each intermediate
value by the two neighbouring squares. The extra error from linear growth
over the gap is already bounded by a constant times the square root.
-/

public section

open Real Filter Asymptotics

namespace PrimeGeometry.Layers

/-- Each list of differences is contained in every taller staircase. -/
theorem stairLog_mono : Monotone (fun k : ℕ => log (stairPeriod k)) := by
  intro j k hjk
  have hd : stairPeriod j ∣ stairPeriod k := by
    refine stairPeriod_dvd_iff.mpr fun a ha b hb => ?_
    exact stairPeriod_dvd_iff.mp (dvd_refl (stairPeriod k)) a (ha.trans hjk) b hb
  have hp := Nat.pos_of_ne_zero (stairPeriod_ne_zero j)
  have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero (stairPeriod_ne_zero k)) hd
  exact log_le_log (by exact_mod_cast hp) (by exact_mod_cast hl)

/-- Interpolate a monotone function with main term 3k between consecutive
square heights. The estimate is uniform from height four onwards. -/
theorem square_interpolation {F : ℕ → ℝ} (hF : Monotone F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m : ℕ, 2 ≤ m → |F (m^2) - 3 * (m : ℝ)^2| ≤ C * (m * log (m : ℝ)^2))
    {k : ℕ} (hk : 4 ≤ k) :
    |F k - 3 * k| ≤ (2*C + 9) * (√(k : ℝ) * log (k : ℝ)^2) := by
  let m := k.sqrt
  have hm : 2 ≤ m := Nat.le_sqrt.mpr hk
  have hlo : m^2 ≤ k := Nat.sqrt_le' k
  have hhi : k ≤ (m+1)^2 := (Nat.lt_succ_sqrt' k).le
  have hlom := hF hlo
  have hhim := hF hhi
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo' : (m : ℝ)^2 ≤ k := by exact_mod_cast hlo
  have hhi' : (k : ℝ) ≤ ((m : ℝ)+1)^2 := by exact_mod_cast hhi
  have hms : (m : ℝ) ≤ √(k : ℝ) := (Real.le_sqrt (by positivity) (by positivity)).mpr hlo'
  have hlog : 1 ≤ log (k : ℝ) := by
    have h₄ : (2 : ℝ)^2 ≤ k := by linarith
    have h₂ := log_le_log (by norm_num) h₄
    rw [log_pow, Nat.cast_ofNat] at h₂
    linarith [log_two_gt_d9]
  have hw := le_mul_of_one_le_right (sqrt_nonneg (k : ℝ)) (one_le_pow₀ hlog (n := 2))
  have hgap : 3 * (((m : ℝ)+1)^2 - (m : ℝ)^2) ≤ 9 * (√(k : ℝ) * log (k : ℝ)^2) := by
    linarith
  have hbound (a : ℕ) (ha : 2 ≤ a) (ham : a ≤ m+1) :
      |F (a^2) - 3 * (a : ℝ)^2| ≤ 2*C * (√(k : ℝ) * log (k : ℝ)^2) := by
    have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have ham' : (a : ℝ) ≤ (m : ℝ)+1 := by exact_mod_cast ham
    have h₁ : (a : ℝ) ≤ 2 * √(k : ℝ) := by linarith
    have h₂ : log (a : ℝ) ≤ log (k : ℝ) := log_le_log (by linarith) (by nlinarith)
    have h₀ : 0 ≤ log (a : ℝ) := log_nonneg (by linarith)
    calc
      _ ≤ C * (a * log (a : ℝ)^2) := h a ha
      _ ≤ C * ((2 * √(k : ℝ)) * log (k : ℝ)^2) := by gcongr
      _ = _ := by ring
  have hl := (abs_le.mp (hbound m hm (by omega))).1
  have hu := (abs_le.mp (hbound (m+1) (by omega) le_rfl)).2
  push_cast at hu
  rw [abs_le]
  constructor <;> linarith

/-- The staircase version of the Riemann hypothesis needs only square heights. -/
theorem staircase_squares_iff_RH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
      |log (stairPeriod (m^2)) - 3 * (m : ℝ)^2| ≤ C * (m * log (m : ℝ)^2)) ↔
    RiemannHypothesis := by
  constructor
  · rintro ⟨C, hC, h⟩
    apply staircase_isBigO_iff_RH.mp
    refine IsBigO.of_bound (2*C + 9) ?_
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with k hk
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ √(k : ℝ) * log (k : ℝ)^2)]
    exact square_interpolation stairLog_mono hC h hk
  · intro hRH
    obtain ⟨C,hC,h⟩ := staircase_iff_RH.mpr hRH
    refine ⟨4*C, by positivity, fun m hm => ?_⟩
    have hs := h (m^2) (by nlinarith)
    rw [Nat.cast_pow, sqrt_sq (by positivity), log_pow, Nat.cast_ofNat] at hs
    linarith

end PrimeGeometry.Layers
