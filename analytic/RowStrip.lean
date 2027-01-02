module

public import RowCriterion

/-!
# A restriction on wider groups

On the last strip both corrections are constant. There the difference
of any two weights is exactly a short sum of Möbius values. A group
of nonnegative masses can save at most twice the variation about a
common reference, times its total mass.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem row_strip_coeff (D k : ℕ) (hd : 1 ≤ D) (hk : D < k) (hu : k < 2*(D+1)) :
    directCoeff D k = -(μ k:ℝ) := by
  have hs : k.divisors.filter (fun d => d ≤ D) = k.properDivisors := by
    ext d
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors h₁,by omega⟩
    · intro h
      have hl := Nat.one_lt_div_of_mem_properDivisors h
      have hmul : 2*d ≤ k := (Nat.le_div_iff_mul_le (Nat.pos_of_mem_properDivisors h)).mp hl
      exact mem_filter.mpr ⟨Nat.properDivisors_subset_divisors h,by omega⟩
  have hz : (∑ d ∈ k.divisors, (μ d : ℝ)) = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f k)
      (coe_moebius_mul_coe_zeta (R := ℝ))
    simpa only [coe_mul_zeta_apply,intCoe_apply,one_apply,ite_eq_right (show k ≠ 1 by omega)] using h
  rw [← Nat.insert_self_properDivisors (show k ≠ 0 by omega),
    sum_insert Nat.self_notMem_properDivisors] at hz
  rw [directCoeff,hs]
  linarith

theorem row_strip_change (D a b : ℕ) (hd : 1 ≤ D) (ha : D < a)
    (hab : a ≤ b) (hb : b < 2*(D+1)) :
    rowCentred D b - rowCentred D a = -(∑ k ∈ Ioc a b, (μ k:ℝ)) := by
  have h (k : ℕ) (hl : D < k) (hu : k < 2*(D+1)) :
      rowCentred D k = directPrefix D k - rowFirst D := by
    have he : k/(D+1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [rowCentred,he,Nat.div_eq_of_lt hu]
  rw [h b (by omega) hb,h a ha (by omega),sub_sub_sub_cancel_right,directPrefix,
    directPrefix,← sum_Ioc_consecutive _ ha.le hab,add_sub_cancel_left,← sum_neg_distrib]
  exact sum_congr rfl fun k hk =>
    row_strip_coeff D k hd (ha.trans (mem_Ioc.mp hk).1) ((mem_Ioc.mp hk).2.trans_lt hb)

theorem row_strip_variation (D a b : ℕ) (hd : 1 ≤ D) (ha : D < a)
    (hab : a ≤ b) (hb : b < 2*(D+1)) :
    |rowCentred D b - rowCentred D a| ≤ (b:ℝ)-a := by
  rw [row_strip_change D a b hd ha hab hb,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Ioc a b, (1:ℝ) := by
      refine sum_le_sum fun k _ => ?_
      exact_mod_cast (abs_moebius_le_one (n := k))
    _ = _ := by simp [Nat.cast_sub hab]

theorem row_group_saving (s : Finset ℕ) (w f : ℕ → ℝ) (c R : ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hf : ∀ j ∈ s, |f j - c| ≤ R) :
    (∑ j ∈ s, |w j * f j|) - |∑ j ∈ s, w j * f j| ≤ 2 * R * ∑ j ∈ s, w j := by
  have h₀ : (∑ j ∈ s, |w j * f j|) ≤ (∑ j ∈ s, w j) * (|c| + R) := by
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [abs_mul,abs_of_nonneg (hw j hj)]
    apply mul_le_mul_of_nonneg_left _ (hw j hj)
    linarith only [abs_sub_abs_le_abs_sub (f j) c,hf j hj]
  have h₁ : |(∑ j ∈ s, w j) * c - ∑ j ∈ s, w j * f j| ≤ (∑ j ∈ s, w j) * R := by
    rw [sum_mul,← sum_sub_distrib,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw j hj),abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hf j hj) (hw j hj)
  have h₂ := (abs_sub_abs_le_abs_sub _ _).trans h₁
  rw [abs_mul,abs_of_nonneg (sum_nonneg hw)] at h₂
  linarith only [h₀,h₂]

end PrimeGeometry.Layers
