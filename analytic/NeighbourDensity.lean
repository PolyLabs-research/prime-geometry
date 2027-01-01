module

public import NeighbourDefs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lengths and mean prime density in a quotient block

Every band below the square root has at least one row. The lower
endpoint of a doubling block is the upper endpoint divided by two,
rounded down, so the block contains at least half the upper endpoint.
-/

public section

namespace PrimeGeometry.Layers

open Real

/-- Every quotient below m occurs at height m². -/
theorem bandLength_pos (m q : ℕ) (hq : 1 ≤ q) (hm : q < m) :
    0 < bandLength m q := by
  have h : q ≤ m^2/(q+1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos q), sq]
    exact Nat.mul_le_mul hm.le hm
  have hi : m^2/(q+1) + 1 ≤ m^2/q := by
    rw [Nat.le_div_iff_mul_le hq]
    calc
      _ ≤ m^2/(q+1) * (q+1) := by rw [add_mul, mul_add, one_mul, mul_one]; omega
      _ ≤ _ := Nat.div_mul_le_self _ _
  rw [bandLength, bandDiff, sub_pos]
  exact_mod_cast Nat.lt_of_succ_le hi

/-- In particular every full doubling block has positive length. -/
theorem blockLength_pos (m a : ℕ) (ha : 1 ≤ a) (hm : 2*a ≤ m) :
    0 < blockLength m a := by
  have h := bandLength_pos m a ha (by omega)
  rw [bandLength, bandDiff, sub_pos] at h
  rw [blockLength, sub_pos]
  exact lt_of_le_of_lt (by exact_mod_cast
    (Nat.div_le_div_left (a := m^2) (by omega : a+1 ≤ 2*a) (Nat.succ_pos a))) h

/-- Uniform control of the block density error from the elementary
Chebyshev estimate and the exact integer endpoints. -/
theorem blockDensity_bound (m a : ℕ) (ha : 1 ≤ a) (hm : 2*a ≤ m) :
    |blockDensity m a - 1| ≤ 3 := by
  have hp := blockLength_pos m a ha hm
  have hl : (↑(m^2/(2*a) : ℕ) : ℝ) ≤ (↑(m^2/a : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_le_div_left (by omega : a ≤ 2*a) ha
  have hhalf : 2 * (↑(m^2/(2*a) : ℕ) : ℝ) ≤ (↑(m^2/a : ℕ) : ℝ) := by
    rw [Nat.mul_comm 2 a, ← Nat.div_div_eq_div_mul]
    exact_mod_cast Nat.mul_div_le (m^2/a) 2
  have hlog : log 4 ≤ 2 := by
    have hlog := log_pow 2 2
    norm_num at hlog
    linarith [log_two_lt_d9]
  have hhi := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) (m^2/a))
  have hu := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) (m^2/a))
  have hlow : 0 ≤ blockDensity m a :=
    div_nonneg (sub_nonneg.mpr (Chebyshev.theta_mono hl)) hp.le
  have htop : blockDensity m a ≤ 4 := by
    rw [blockDensity, div_le_iff₀ hp, blockLength]
    linarith only [hhalf, hhi, hu, Chebyshev.theta_nonneg (↑(m^2/(2*a) : ℕ))]
  rw [abs_le]
  constructor <;> linarith only [hlow, htop]

end PrimeGeometry.Layers
