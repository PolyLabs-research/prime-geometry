module

public import NestShell

/-!
# Exact absolute mass of one nested shell

In every nontrivial shell, only the highest class has positive
weight. The signed sum is one, so twice the top weight minus one
gives the sum of magnitudes.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem nest_geometric_sum (h l : ℕ) :
    ∑ k ∈ Icc h (h+l), (2:ℝ)^(k-h-1) = 2^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, sum_Icc_succ_top (by omega), ih,
      show h+l+1-h-1 = l by omega, pow_succ]
    ring

private theorem nest_mass_top (h l : ℕ) :
    nestShellWeight h (h+l+1) (l+1) = (2:ℝ)^l := by
  unfold nestShellWeight
  rw [ite_eq_left (by omega), show h+l+1-h = l+1 by omega, Nat.add_sub_cancel]
  push_cast
  ring

/-- The complete signed class sum of a shell is one. -/
theorem nest_signed_mass (h l : ℕ) :
    ∑ k ∈ Icc h (h+l), nestShellWeight h k l = 1 := by
  induction l with
  | zero => simp [nestShellWeight]
  | succ l ih =>
    have head : (∑ k ∈ Icc h (h+l), nestShellWeight h k (l+1)) =
        ∑ k ∈ Icc h (h+l), (nestShellWeight h k l - (2:ℝ)^(k-h-1)) := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hk₀,hk₁⟩ := mem_Icc.mp hk
      unfold nestShellWeight
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      push_cast
      ring
    rw [← Nat.add_assoc, sum_Icc_succ_top (by omega), nest_mass_top,
      head, sum_sub_distrib, ih, nest_geometric_sum, sub_add_cancel]

/-- Sharp mass on the full supporting interval of classes. -/
theorem nest_mass_exact (h l : ℕ) :
    (∑ k ∈ Icc h (h+l), |nestShellWeight h k l|) =
      if l = 0 then (1:ℝ) else 2^l - 1 := by
  cases l with
  | zero => simp [nestShellWeight]
  | succ l =>
    have hs := nest_signed_mass h (l+1)
    rw [← Nat.add_assoc, sum_Icc_succ_top (by omega), nest_mass_top] at hs
    have head : (∑ k ∈ Icc h (h+l), |nestShellWeight h k (l+1)|) =
        -(∑ k ∈ Icc h (h+l), nestShellWeight h k (l+1)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k hk => abs_of_nonpos ?_
      obtain ⟨hk₀,hk₁⟩ := mem_Icc.mp hk
      unfold nestShellWeight
      rw [ite_eq_left (by omega)]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      have hl : ((k-h:ℕ):ℝ) ≤ l := by exact_mod_cast (show k-h ≤ l by omega)
      push_cast
      linarith
    rw [← Nat.add_assoc, sum_Icc_succ_top (by omega), nest_mass_top,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^l), head, ite_eq_right (by omega), pow_succ]
    linarith

/-- Any finite selection of classes costs at most the complete shell mass. -/
theorem nest_mass (s : Finset ℕ) (h l : ℕ) :
    (∑ k ∈ s, |nestShellWeight h k l|) ≤
      if l = 0 then (1:ℝ) else 2^l - 1 := by
  rw [← nest_mass_exact]
  let t := s.filter (fun k => k ∈ Icc h (h+l))
  have he : (∑ k ∈ t, |nestShellWeight h k l|) = ∑ k ∈ s, |nestShellWeight h k l| := by
    refine sum_subset (filter_subset _ _) ?_
    intro k hk hn
    have hkm : ¬ (h ≤ k ∧ k ≤ h+l) :=
      fun h' => hn (mem_filter.mpr ⟨hk,mem_Icc.mpr h'⟩)
    simp [nestShellWeight, hkm]
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hk => (mem_filter.mp hk).2)
    (fun _ _ _ => abs_nonneg _)

end PrimeGeometry.Layers
