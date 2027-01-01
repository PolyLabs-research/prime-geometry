module

public import MixDefs

/-!
# Discrepancy of parity differences on consecutive quotients

A block of u terms has the opposite signs to the next block of u terms.
The prefix of the centred sequence stays between −u and zero. This
controls every interval without waiting for a common period.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private noncomputable def signBlock (u t : ℕ) : ℝ :=
  2 * (↑(t/u % 2) : ℝ) - 1

private theorem signBlock_prefix (u n : ℕ) (hu : 1 ≤ u) :
    (∑ t ∈ range n, signBlock u t) ∈ Set.Icc (-(u:ℝ)) 0 := by
  have first (k : ℕ) (hk : k ≤ u) : (∑ t ∈ range k, signBlock u t) = -(k:ℝ) := by
    have he : ∀ t ∈ range k, signBlock u t = -1 := by
      intro t ht
      simp [signBlock, Nat.div_eq_of_lt ((mem_range.mp ht).trans_le hk)]
    rw [sum_congr rfl he]
    simp
  have flip (t : ℕ) : signBlock u (u+t) = -signBlock u t := by
    have hq : (u+t)/u = t/u + 1 := by rw [Nat.add_comm, Nat.add_div_right _ hu]
    have h : ((t/u + 1) % 2 : ℕ) + t/u % 2 = 1 := by omega
    have hc : (↑((t/u + 1) % 2) : ℝ) + ↑(t/u % 2) = 1 := by exact_mod_cast h
    unfold signBlock
    rw [hq]
    linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ u
    · rw [first n hn]
      exact ⟨neg_le_neg (by exact_mod_cast hn), neg_nonpos.mpr (by positivity)⟩
    obtain ⟨hl,hh⟩ := ih (n-u) (by omega)
    rw [show n = u+(n-u) by omega, sum_range_add, first u le_rfl]
    simp only [flip, sum_neg_distrib]
    exact ⟨by linarith, by linarith⟩

private theorem signBlock_sum (u l h : ℕ) (hu : 1 ≤ u) :
    |∑ t ∈ Ico l h, signBlock u t| ≤ u := by
  by_cases hh : l ≤ h
  · obtain ⟨h₁,h₂⟩ := signBlock_prefix u h hu
    obtain ⟨h₃,h₄⟩ := signBlock_prefix u l hu
    have he := sum_range_add_sum_Ico (signBlock u) hh
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp [Ico_eq_empty_of_le (le_of_not_ge hh)]

/-- The cost depends on the two block widths alone, even on a long interval. -/
theorem parityGap_sum_le (u v l h : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |∑ t ∈ Ico l h, parityGap u v t| ≤ ((u:ℝ) + v)/2 := by
  have he : 2 * (∑ t ∈ Ico l h, parityGap u v t) =
      (∑ t ∈ Ico l h, signBlock u t) - ∑ t ∈ Ico l h, signBlock v t := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    unfold signBlock parityGap
    ring
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm, ← abs_of_pos
    (by norm_num : (0:ℝ) < 2), ← abs_mul, he]
  exact (abs_sub _ _).trans (add_le_add (signBlock_sum u l h hu) (signBlock_sum v l h hv))

end PrimeGeometry.Layers
