module

public import CombinedFirst
public import CombinedRows
public import CombinedLevel

/-!
# Absolute values on individual prime rows cannot finish the proof

For arbitrarily large heights whose first group is early and retained,
even the very first band exceeds any fixed multiple of m log² m
if each row is charged separately. This uses the actual prime jumps.
It says nothing negative about the signed sum within that group.
-/

public section

namespace PrimeGeometry.Layers

open Finset Real

private theorem cost_at_least_one (k : ℕ) (hk : 1 ≤ k) : 1 ≤ totalCost k := by
  have h : removalWeight 1 = 1 := by rw [removalWeight, ite_eq_right (by decide : ¬1 < 1)]
  unfold totalCost
  simpa only [h, abs_one] using single_le_sum
    (f := fun r => |removalWeight r|) (fun _ _ => abs_nonneg _)
    (mem_Ioc.mpr ⟨Nat.zero_lt_one, hk⟩ : 1 ∈ Ioc 0 k)

private theorem retained_first (m : ℕ)
    (h : 900 * (overlapLevel m)^4 < m) :
    8 ≤ m ∧ 2 * (15 * overlapLevel m) ≤ m ∧
    (15 * overlapLevel m)^2 < overlapCut m * m ∧
    ((15 * overlapLevel m:ℕ):ℝ) * (overlapCut m:ℝ)^2 < (m:ℝ) * totalCost (overlapCut m) := by
  have hl : 1 ≤ overlapLevel m := by unfold overlapLevel; omega
  have hk : 1 ≤ overlapCut m := by unfold overlapCut; omega
  have hm : 1 ≤ (overlapLevel m)^4 := Nat.one_le_pow 4 _ hl
  have h1 := pow_le_pow_right₀ hl (by decide : 1 ≤ 4)
  have h2 := pow_le_pow_right₀ hl (by decide : 2 ≤ 4)
  have h3 := pow_le_pow_right₀ hl (by decide : 3 ≤ 4)
  rw [pow_one] at h1
  refine ⟨by omega, by omega, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_left m hk)
    rw [mul_pow]
    omega
  · refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) m)
      (cost_at_least_one _ hk))
    have ht : (15 * overlapLevel m) * (overlapCut m)^2 < m := by
      calc
        _ ≤ (15 * overlapLevel m) * (5 * overlapLevel m)^2 := by
          gcongr
          unfold overlapCut
          omega
        _ = 375 * (overlapLevel m)^3 := by ring
        _ < _ := by omega
    exact_mod_cast ht

/-- For every C and minimum height, there is a complete, retained early
group whose first band alone violates the proposed rowwise bound. -/
theorem absoluteRows_obstruction (C : ℝ) (hc : 0 ≤ C) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ 8 ≤ m ∧ 2 * (15 * overlapLevel m) ≤ m ∧
      (15 * overlapLevel m)^2 < overlapCut m * m ∧
      ((15 * overlapLevel m:ℕ):ℝ) * (overlapCut m:ℝ)^2 < (m:ℝ) * totalCost (overlapCut m) ∧
      C * (m * log (m:ℝ)^2) < absoluteRows m (15 * overlapLevel m) := by
  obtain ⟨m,t,ht,hm⟩ := large_dyadic_level (900 * (C+1) + N)
  have hl : 1 ≤ overlapLevel m := by unfold overlapLevel; omega
  have hl' : (1:ℝ) ≤ overlapLevel m := by exact_mod_cast hl
  have hl4 := one_le_pow₀ hl' (n := 4)
  have hd : 900 * (overlapLevel m:ℝ)^4 < (m:ℝ) := by
    refine lt_of_le_of_lt ?_ hm
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
  obtain ⟨h8,h2,he,hr⟩ := retained_first m (by exact_mod_cast hd)
  have hN : (N:ℝ) ≤ m := by
    refine le_trans ?_ hm.le
    exact (le_mul_of_one_le_right (Nat.cast_nonneg N) hl4).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine ⟨m, by exact_mod_cast hN, h8, h2, he, hr, ?_⟩
  have hp : 0 < (m:ℝ) := by exact_mod_cast show 0 < m by omega
  have ha := absoluteRows_lower m (15 * overlapLevel m) (by omega) h8 h2
  rw [first_dyadic_weight m t ht, abs_neg, abs_of_pos (by positivity : 0 < (2:ℝ)^t)] at ha
  push_cast at ha
  have hlm : log (m:ℝ) ≤ (overlapLevel m:ℝ) := by
    simpa [overlapLevel] using (Nat.lt_floor_add_one (log (m:ℝ))).le
  have hs := pow_le_pow_left₀ (log_nonneg (by exact_mod_cast show 1 ≤ m by omega)) hlm 2
  have hcm : 900*C*(overlapLevel m:ℝ)^4 < m := by
    refine lt_of_le_of_lt ?_ hm
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 4 * (15 * (overlapLevel m:ℝ))^2 by positivity)
  refine lt_of_lt_of_le ?_ ha
  have hpow := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := t)
  linarith only [mul_lt_mul_of_pos_right hcm hp,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ 900*C*(m:ℝ)*(overlapLevel m:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right hpow (sq_nonneg (m:ℝ))]

end PrimeGeometry.Layers
