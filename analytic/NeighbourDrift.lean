module

public import NeighbourDefs
public import NeighbourMask
public import NeighbourAbel

/-!
# Signed lengths in a group of neighbouring bands

Replace both floor endpoints by real division. The difference of
the two rounding errors has absolute value at most one. The smooth
part is controlled by the discrepancy of the weight sequence.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem floor_gap (n q : ℕ) (hq : 0 < q) :
    (↑(n/q : ℕ) : ℝ) ≤ (n:ℝ)/q ∧ (n:ℝ)/q ≤ (↑(n/q : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < (q:ℝ)), add_mul, one_mul]
  exact_mod_cast (Nat.lt_div_mul_add hq (a := n)).le

theorem bandLength_rounding (m q : ℕ) (hq : 1 ≤ q) :
    |bandLength m q - ((m:ℝ)^2 / q - (m:ℝ)^2 / ((q:ℝ)+1))| ≤ 1 := by
  have h₁ := floor_gap (m^2) q hq
  have h₂ := floor_gap (m^2) (q+1) (Nat.succ_pos q)
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] at h₁ h₂
  unfold bandLength bandDiff
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

/-- The drift bound is uniform in the height. The first cost decays by
a factor of four upon doubling a, the second grows only linearly. -/
theorem blockDrift_bound (m a : ℕ) (ha : 1 ≤ a) :
    |blockDrift m a| ≤ 11 * (overlapCut m:ℝ)^3 * (m:ℝ)^2 / (a:ℝ)^2 +
      3 * (overlapCut m:ℝ)^2 * a := by
  have hk : 1 ≤ overlapCut m := by unfold overlapCut overlapLevel; omega
  let v (q : ℕ) := (m:ℝ)^2 / q - (m:ℝ)^2 / ((q:ℝ)+1)
  have hs := smooth_band_bound (bandWeight m) (m^2) a (2*a) ha
    (D := 11 * (overlapCut m:ℝ)^3) (by positivity)
    (fun t => rowWeight_discrepancy _ _ t hk)
  rw [Nat.cast_pow] at hs
  let A := ∑ q ∈ Ico a (2*a), bandWeight m q * v q
  have hd : |blockDrift m a - A| ≤ 3 * (overlapCut m:ℝ)^2 * a := by
    unfold blockDrift A
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _q ∈ Ico a (2*a), 3 * (overlapCut m:ℝ)^2 := by
        refine sum_le_sum fun q hq => ?_
        rw [← mul_sub, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (bandLength_rounding m q (ha.trans (mem_Ico.mp hq).1))).trans
          (rowWeight_bound _ _ hk)
      _ = _ := by
        rw [sum_const, Nat.card_Ico, show 2*a-a = a by omega, nsmul_eq_mul, mul_comm]
  have hs' : |A| ≤ 11 * (overlapCut m:ℝ)^3 * (m:ℝ)^2 / (a:ℝ)^2 := hs
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hs', abs_le.mp hd]

end PrimeGeometry.Layers
