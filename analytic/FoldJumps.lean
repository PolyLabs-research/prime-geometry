module

public import FoldCriterion
public import SharedStrip

/-!
# What the first two strips have in common

Both odd-column strips use the same cumulative Möbius sum. Only
one known correction separates them. Even positions never add a jump.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset
open ArithmeticFunction (moebius)
open scoped ArithmeticFunction.Moebius

theorem fold_step_flat (t d : ℕ) (hd : Odd d) (he : 2 ∣ t+1) :
    foldStep d (t+1) = foldStep d t := by
  have hi : 2*d ∣ t+1 ↔ d ∣ t+1 := by
    rw [← (Nat.coprime_two_left.mpr hd).lcm_eq_mul,Nat.lcm_dvd_iff,and_iff_right he]
  rw [foldStep,foldStep,Nat.succ_div,Nat.succ_div]
  simp only [hi]
  push_cast
  ring

theorem fold_even_flat (D t : ℕ) (he : 2 ∣ t+1) :
    foldWeight D (t+1) = foldWeight D t := by
  have h : foldPrefix D (t+1) = foldPrefix D t := by
    unfold foldPrefix
    by_cases ht : D ≤ t
    · rw [sum_filter, sum_filter, sum_Ioc_succ_top ht]
      simp [he]
    · rw [Ioc_eq_empty_of_le (show t+1 ≤ D by omega), Ioc_eq_empty_of_le (by omega : t ≤ D)]
  have ho : Odd (D*2+1) := ⟨D,by omega⟩
  have hp : Odd (3*(D*2+1)) := (show Odd 3 by decide).mul ho
  rw [foldWeight,foldWeight,h,fold_step_flat _ _ ho he,fold_step_flat _ _ hp he]

theorem fold_two_strips (D t : ℕ) (hd : 1 ≤ D) (ht : t < 3*(D+1)) :
    foldWeight D t =
      -(∑ k ∈ (Ioc D t).filter (fun k => ¬ 2 ∣ k), (μ k:ℝ)) -
      (if D*2+1 ≤ t then foldFirst D else 0) := by
  have h : foldPrefix D t = -(∑ k ∈ (Ioc D t).filter (fun k => ¬ 2 ∣ k), (μ k:ℝ)) := by
    rw [foldPrefix,← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    obtain ⟨ha,hb⟩ := mem_Ioc.mp h₁
    by_cases hu : k < 2*(D+1)
    · exact row_strip_coeff D k hd ha hu
    · rw [shared_second_coeff D k hd (by omega) (by omega),ite_eq_right h₂,sub_zero]
  rw [foldWeight,h]
  have hz : foldStep (3*(D*2+1)) t = 0 := by
    simp [foldStep,Nat.div_eq_of_lt (show t < 3*(D*2+1) by omega),
      Nat.div_eq_of_lt (show t < 2*(3*(D*2+1)) by omega)]
  rw [hz,mul_zero,sub_zero,foldStep,Nat.div_eq_of_lt (show t < 2*(D*2+1) by omega)]
  split
  · have hv : t/(D*2+1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [hv]
  · simp [Nat.div_eq_of_lt (show t < D*2+1 by omega)]

end PrimeGeometry.Layers
