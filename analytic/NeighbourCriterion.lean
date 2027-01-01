module

public import NeighbourBlocks
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Neighbouring prime densities in the overlap criterion

The final incomplete group has a bounded absolute cost. In complete
groups with a² ≥ Km, one can remove the block density contribution
unconditionally. The remaining signed test is equivalent to RH.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real

/-- An incomplete last group uses only integer rows through 2m. -/
theorem bandTotal_last (m a : ℕ) (ha : 1 ≤ a) (hm : m < 2*a) :
    |bandTotal m a m thetaError| ≤ 18 * (overlapCut m:ℝ)^2 * m := by
  by_cases h : a ≤ m
  · have htop : m^2/a ≤ 2*m := Nat.div_le_of_le_mul (by
      calc
        m^2 = m*m := sq _
        _ ≤ (2*a)*m := Nat.mul_le_mul_right _ hm.le
        _ = a*(2*m) := by ring)
    have hk : 1 ≤ overlapCut m := by unfold overlapCut overlapLevel; omega
    have hl : log 4 ≤ 2 := by
      have he := log_pow 2 2
      norm_num at he
      linarith [log_two_lt_d9]
    unfold bandTotal
    rw [← rows_to_bands _ _ _ _ _ ha h]
    have hd := overlap_prefix (fun j => bandWeight m (m^2/j))
      (B := 3 * (overlapCut m:ℝ)^2) (by positivity)
      (fun j => rowWeight_bound _ _ hk) (2*m)
    have hsub : Ioc (m^2/m) (m^2/a) ⊆ Ioc 0 (2*m) :=
      Ioc_subset_Ioc (Nat.zero_le _) htop
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => abs_nonneg _)).trans (hd.trans ?_))
    have ht : Chebyshev.theta (↑(2*m : ℕ)) ≤ 2 * (↑(2*m : ℕ) : ℝ) :=
      (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
        (mul_le_mul_of_nonneg_right hl (by positivity))
    push_cast at ht ⊢
    linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (overlapCut m:ℝ)^2)]
  · rw [bandTotal, Ico_eq_empty_of_le (by omega : m ≤ a), sum_empty, abs_zero]
    positivity

private theorem blocks_diff (m a : ℕ) (ha : 1 ≤ a) :
    |bandTotal m a m thetaError - fullBlocks m (blockReading m) a| ≤
      fullBlocks m (blockLoss m) a + 18 * (overlapCut m:ℝ)^2 * m := by
  conv_lhs => rw [fullBlocks]
  conv_rhs => rw [fullBlocks]
  by_cases hm : 2*a ≤ m
  · have h : 0 < a ∧ 2*a ≤ m := ⟨ha,hm⟩
    have he : bandTotal m a m thetaError =
        bandTotal m a (2*a) thetaError + bandTotal m (2*a) m thetaError :=
      (sum_Ico_consecutive _ (by omega : a ≤ 2*a) hm).symm
    rw [ite_eq_left h, ite_eq_left h, he, add_sub_add_comm, add_assoc]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (blocks_diff m (2*a) (by omega)))
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, zero_add]
    exact bandTotal_last m a ha (by omega)
termination_by m-a
decreasing_by omega

/-- The remaining test uses early signed groups and late changes of density. -/
noncomputable def neighbourTest (m : ℕ) : ℝ :=
  fullBlocks m (blockReading m) (15*overlapLevel m)

/-- A uniform bound for the total substitution and the last incomplete group. -/
theorem neighbourTest_error (m : ℕ) :
    |overlapCore m - neighbourTest m| ≤ 71 * (overlapCut m:ℝ)^2 * m := by
  have ha : 1 ≤ 15 * overlapLevel m := by unfold overlapLevel; omega
  rw [overlapCore_bands]
  refine (blocks_diff m _ ha).trans ?_
  linarith only [blockLoss_sum m _ ha]

/-- A signed estimate for the new readings is exactly the RH criterion. -/
theorem neighbourTest_iff_RH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
      |neighbourTest m| ≤ C * (m * log (m:ℝ)^2)) ↔ RiemannHypothesis := by
  obtain ⟨B,hB,h⟩ := overlap_core_error
  refine overlap_transfer neighbourTest (B := B + 15975) (by positivity) fun m hm => ?_
  have hd : |overlapCore m - neighbourTest m| ≤ 15975 * (m * log (m:ℝ)^2) := by
    refine (neighbourTest_error m).trans ?_
    calc
      _ ≤ 71 * (15 * log (m:ℝ))^2 * m := by
        gcongr
        exact overlapCut_bound m hm
      _ = _ := by ring
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hd, abs_le.mp (h m hm)]

end PrimeGeometry.Layers
