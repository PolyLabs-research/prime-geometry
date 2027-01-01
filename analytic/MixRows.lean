module

public import MixOld
public import MixNew

/-!
# Combining the two contributions before summing

The second reading only reaches rows j with ⌊m²/j⌋ ≥ ae ≥ 2a.
On every such row the shifted weight and the relocated copies can both
be written as parity differences. Their sum is constant on each band.
-/

public section

namespace PrimeGeometry.Layers

open Finset

/-- The two sources of weight act on the same increment at each row. -/
theorem secondReading_rows (m a r d e : ℕ) (hm : 1 ≤ m) (ha : 1 ≤ a) (hr : 1 ≤ r)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*d) (f : ℕ → ℝ) (hf : f 0 = 0) :
    secondReading m a r d e f = ∑ j ∈ Ioc 0 (m^2/(a*e)),
      combinedWave m a r d e (m^2/j) * (f j - f (j-1)) := by
  rw [secondReading, afterSecond, frontCopies_rows m a d e hm ha hd he hg f hf,
    ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨hj₀,hj₁⟩ := mem_Ioc.mp hj
  have ht : 2*a ≤ m^2/j := by
    calc
      _ ≤ a*e := by
        rw [Nat.mul_comm 2]
        exact Nat.mul_le_mul_left a (by omega)
      _ ≤ _ := by
        rw [Nat.le_div_iff_mul_le hj₀, Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos ha (hd.trans he.le))).mp hj₁
  rw [shiftWeight_wave m a r _ ha hr ht (Nat.div_le_self _ _), combinedWave, add_mul]

/-- Group the combined coefficients by the quotient, from ae through m². -/
theorem secondReading_bands (m a r d e : ℕ) (hm : 1 ≤ m) (ha : 1 ≤ a) (hr : 1 ≤ r)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*d) (hab : a*e ≤ m^2+1)
    (f : ℕ → ℝ) (hf : f 0 = 0) :
    secondReading m a r d e f = ∑ t ∈ Ico (a*e) (m^2+1),
      combinedWave m a r d e t * bandDiff f (m^2) t := by
  rw [secondReading_rows m a r d e hm ha hr hd he hg f hf,
    ← rows_to_bands _ _ _ _ _ (Nat.mul_pos ha (hd.trans he.le)) hab,
    Nat.div_eq_of_lt (Nat.lt_succ_self (m^2))]

end PrimeGeometry.Layers
