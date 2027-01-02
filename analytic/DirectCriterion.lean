module

public import DirectBound

/-!
# What is left after removing the large prime-power arguments?

Exchange the two axes of the product region. Only the small prime
powers, a cumulative integer weight, and an explicit area term remain.
The estimate for this signed remainder is equivalent to RH.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real Filter ArithmeticFunction

noncomputable def directPrefix (D t : ℕ) := ∑ k ∈ Ioc D t, directCoeff D k

noncomputable def directArea (n D : ℕ) :=
  ∑ k ∈ Ioc D n, directCoeff D k * ((n:ℝ)/k - (1 + eulerMascheroniConstant))

theorem direct_rows (n D : ℕ) :
    directTail n D =
      (∑ j ∈ Ioc 0 (n/(D+1)), vonMangoldt j * directPrefix D (n/j)) - directArea n D := by
  have hsplit : directTail n D =
      (∑ k ∈ Ioc D n, ∑ j ∈ Ioc 0 (n/k), vonMangoldt j * directCoeff D k) -
        directArea n D := by
    unfold directTail directArea
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [directValue, Chebyshev.psi,Nat.floor_natCast,← sum_mul]
    ring
  rw [hsplit]
  congr 1
  unfold directPrefix
  simp_rw [mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.2,z.1⟩) (fun z _ => ⟨z.2,z.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨k,j⟩ h
    obtain ⟨hk,hj⟩ := mem_sigma.mp h
    obtain ⟨hd,_⟩ := mem_Ioc.mp hk
    obtain ⟨hj₀,hj₁⟩ := mem_Ioc.mp hj
    have hb := (Nat.le_div_iff_mul_le (show 0 < k from (Nat.zero_le D).trans_lt hd)).mp hj₁
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hj₀,(Nat.le_div_iff_mul_le (Nat.succ_pos D)).mpr
      ((Nat.mul_le_mul_left j hd).trans hb)⟩,mem_Ioc.mpr ⟨hd,(Nat.le_div_iff_mul_le hj₀).mpr
        (by rwa [Nat.mul_comm])⟩⟩
  · rintro ⟨j,k⟩ h
    obtain ⟨hj,hk⟩ := mem_sigma.mp h
    obtain ⟨hd,hk₁⟩ := mem_Ioc.mp hk
    have hj₀ := (mem_Ioc.mp hj).1
    have hb := (Nat.le_div_iff_mul_le hj₀).mp hk₁
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hd,hk₁.trans (Nat.div_le_self _ _)⟩,
      mem_Ioc.mpr ⟨hj₀,(Nat.le_div_iff_mul_le (show 0 < k from (Nat.zero_le D).trans_lt hd)).mpr
        (by rwa [Nat.mul_comm])⟩⟩
  · rintro ⟨k,j⟩ _; rfl
  · rintro ⟨j,k⟩ _; rfl

def DirectTailBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ d e, FrontPair (shiftDepth m (15*overlapLevel m)) d e →
      |directReading m e| ≤ C * (m * √(log (m:ℝ)))

theorem direct_tail_iff : DirectTailBound ↔ NestComparisonBound := by
  obtain ⟨B,hB,hb⟩ := direct_bound
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨B+C,by positivity,?_⟩
    filter_upwards [hb,h] with m h₀ h₁
    intro d e hf
    have ht := abs_sub (nestComparison m e + directReading m e) (directReading m e)
    rw [add_sub_cancel_right] at ht
    linarith only [h₀ d e hf,h₁ d e hf,ht]
  · rintro ⟨C,hC,h⟩
    refine ⟨B+C,by positivity,?_⟩
    filter_upwards [hb,h] with m h₀ h₁
    intro d e hf
    have ht := abs_sub (nestComparison m e + directReading m e) (nestComparison m e)
    rw [add_sub_cancel_left] at ht
    linarith only [h₀ d e hf,h₁ d e hf,ht]

/-- This is a reduction. No uniform bound on the tail is assumed in
the proof of the equivalence or established unconditionally here. -/
theorem direct_iff_RH : DirectTailBound ↔ RiemannHypothesis :=
  direct_tail_iff.trans nest_comparison_iff_RH

end PrimeGeometry.Layers
