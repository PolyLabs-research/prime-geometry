module

public import UpperTerms
public import ReversalWindow

/-!
# The last unpaired hit

At a fixed width u, a hit left over after pairing must lie in the
last u positions. Only one multiple can occur there. When 2u ≤ m,
that band contains at most five rows.
-/

public section

namespace PrimeGeometry.Layers

open Real Finset

private theorem narrow_band (m t : ℕ) (ht : 1 ≤ t) (hm : m ≤ 2*t) :
    m^2/t - m^2/(t+1) ≤ 5 := by
  have h₁ := Nat.div_mul_le_self (m^2) t
  have h₂ := (Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).mp (Nat.lt_succ_self (m^2/(t+1)))
  have h₃ : m^2/(t+1) ≤ 4*t := by
    apply Nat.div_le_of_le_mul
    nlinarith [Nat.pow_le_pow_left hm 2]
  have h₄ : m^2/t*t ≤ (m^2/(t+1) + 5)*t := by
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h₂
    rw [Nat.add_mul]
    omega
  have := Nat.le_of_mul_le_mul_right h₄ ht
  omega

private theorem narrow_error (m t : ℕ) (ht : 1 ≤ t) (hm : m ≤ 2*t) :
    |bandDiff thetaError (m^2) t| ≤ 5 * (1 + log (m^2 : ℝ)) := by
  have hle : m^2/(t+1) ≤ m^2/t := Nat.div_le_div_left (Nat.le_succ t) ht
  have hl : 0 ≤ log (m^2 : ℝ) := by
    exact_mod_cast log_natCast_nonneg (m^2)
  rw [bandDiff, ← sum_Ico_sub thetaError hle]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Ico (m^2/(t+1)) (m^2/t), (1 + log (m^2 : ℝ)) := by
      refine sum_le_sum fun j hj => ?_
      have h : j+1 ≤ m^2 := (Nat.succ_le_of_lt (mem_Ico.mp hj).2).trans (Nat.div_le_self _ _)
      rw [add_comm (1 : ℝ)]
      apply (theta_step j).trans
      exact add_le_add_left (log_le_log (by positivity) (by exact_mod_cast h)) _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast narrow_band m t ht hm) (by positivity)

/-- An unpaired band at the right edge costs at most five row errors,
uniformly over the position of the translated signs. -/
theorem edgeAtom_bound (m A u x : ℕ) (hA : 1 ≤ A) (hu : 1 ≤ u) (hm : 2*u ≤ m) :
    |edgeAtom (bandDiff thetaError (m^2)) A m u x| ≤ 5 * (1 + Real.log (m^2 : ℝ)) := by
  unfold edgeAtom
  let S := (Ico A m).filter (fun t => (t-A)/u % 2 = 0 ∧ m ≤ t+u)
  by_cases hn : ∃ t ∈ S, u ∣ t+x
  · obtain ⟨t,ht,hd⟩ := hn
    have ⟨ht₁,ht₂⟩ := mem_filter.mp ht
    have ⟨ht₃,ht₄⟩ := mem_Ico.mp ht₁
    rw [sum_eq_single_of_mem t ht]
    · rw [abs_mul, dilatedSign, ite_eq_left hd, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact narrow_error m t (hA.trans ht₃) (by omega)
    · intro k hk hne
      obtain ⟨hk₁,hk₂⟩ := mem_filter.mp hk
      have hk₃ := (mem_Ico.mp hk₁).2
      have hnd : ¬ u ∣ k+x := by
        intro hdk
        rcases lt_or_gt_of_ne hne with h | h
        · have := Nat.le_of_dvd (by omega : 0 < t+x-(k+x)) (Nat.dvd_sub hd hdk)
          omega
        · have := Nat.le_of_dvd (by omega : 0 < k+x-(t+x)) (Nat.dvd_sub hdk hd)
          omega
      rw [dilatedSign, ite_eq_right hnd, zero_mul]
  · have hl : 0 ≤ log (m^2 : ℝ) := by
      exact_mod_cast log_natCast_nonneg (m^2)
    rw [sum_eq_zero, abs_zero]
    · positivity
    · intro t ht
      have hd : ¬ u ∣ t+x := fun h => hn ⟨t,ht,h⟩
      rw [dilatedSign, ite_eq_right hd, zero_mul]

end PrimeGeometry.Layers
