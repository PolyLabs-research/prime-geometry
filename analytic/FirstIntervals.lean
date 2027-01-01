module

public import FirstPair
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The test written as two ordinary sums over primes

At square height m² the linear term differs from m²/60 by an amount
between -3/4 and 29/15. Both rounding extremes occur.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset

/-- Logarithmic prime weight in the half-open interval (a,b]. -/
noncomputable def intervalLog (a b : ℕ) : ℝ :=
  ∑ p ∈ Ioc a b with Nat.Prime p, log (p:ℝ)

theorem intervalLog_eq {a b : ℕ} (h : a ≤ b) :
    intervalLog a b = Chebyshev.theta b - Chebyshev.theta a := by
  simp only [intervalLog, Chebyshev.theta, Nat.floor_natCast, sum_filter]
  rw [← sum_Ioc_consecutive _ (Nat.zero_le a) h, add_sub_cancel_left]

/-- The rounding correction at a square height. -/
noncomputable def firstRounding (m : ℕ) : ℝ :=
  3*(↑(m^2/4 : ℕ):ℝ) - 2*(↑(m^2/5 : ℕ):ℝ) - (↑(m^2/3 : ℕ):ℝ) - (m:ℝ)^2/60

theorem first_rounding_bounds (m : ℕ) : -3/4 ≤ firstRounding m ∧ firstRounding m ≤ 29/15 := by
  have h₃ : m^2 % 3 ≤ 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt m (by decide : 0 < 3)
    interval_cases h : m % 3 <;> decide
  have h₄ : m^2 % 4 ≤ 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt m (by decide : 0 < 4)
    interval_cases h : m % 4 <;> decide
  have hl : 120*(m^2/5) + 60*(m^2/3) + m^2 ≤ 180*(m^2/4) + 45 := by omega
  have hu : 180*(m^2/4) ≤ 120*(m^2/5) + 60*(m^2/3) + m^2 + 116 := by omega
  have l : 120*(↑(m^2/5 : ℕ):ℝ) + 60*(↑(m^2/3 : ℕ):ℝ) + (m:ℝ)^2 ≤
      180*(↑(m^2/4 : ℕ):ℝ) + 45 := by exact_mod_cast hl
  have u : 180*(↑(m^2/4 : ℕ):ℝ) ≤ 120*(↑(m^2/5 : ℕ):ℝ) + 60*(↑(m^2/3 : ℕ):ℝ) +
      (m:ℝ)^2 + 116 := by exact_mod_cast hu
  unfold firstRounding
  constructor <;> linarith only [l,u]

theorem first_rounding_sharp : firstRounding 15 = -3/4 ∧ firstRounding 8 = 29/15 := by
  norm_num [firstRounding]

theorem first_intervals_eq (m : ℕ) :
    2 * intervalLog (m^2/5) (m^2/4) - intervalLog (m^2/4) (m^2/3) - (m:ℝ)^2/60 =
      tilted thetaError (m^2) + firstRounding m := by
  rw [intervalLog_eq (Nat.div_le_div_left (by decide : 4 ≤ 5) (by decide)),
    intervalLog_eq (Nat.div_le_div_left (by decide : 3 ≤ 4) (by decide))]
  unfold tilted thetaError firstRounding
  ring

/-- Each prime is assigned by its position relative to three endpoints.
The only remaining main term is m²/60. -/
theorem first_intervals_iff_RH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
      |2 * intervalLog (m^2/5) (m^2/4) - intervalLog (m^2/4) (m^2/3) - (m:ℝ)^2/60| ≤
        C * (m * log (m:ℝ)^2)) ↔ RiemannHypothesis := by
  rw [← first_theta_iff_RH]
  have hd (m : ℕ) (hm : 2 ≤ m) : |firstRounding m| ≤ 4 * (m * log (m:ℝ)^2) := by
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hl : 1/2 ≤ log (m:ℝ) := by linarith [log_two_gt_d9, log_le_log (by norm_num) hm']
    have ht : 1/4 ≤ log (m:ℝ)^2 := by nlinarith
    rw [abs_le]
    constructor <;> linarith only [first_rounding_bounds m, mul_le_mul hm' ht (by norm_num)
      (Nat.cast_nonneg (α := ℝ) m)]
  simp_rw [first_intervals_eq]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C+4, by positivity, fun m hm => ?_⟩
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h m hm), abs_le.mp (hd m hm)]
  · rintro ⟨C,hC,h⟩
    refine ⟨C+4, by positivity, fun m hm => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h m hm) (hd m hm))

end PrimeGeometry.Layers
