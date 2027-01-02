module

public import FoldSpacing

/-!
# Keeping only the odd columns of the original product region
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset
open ArithmeticFunction (vonMangoldt)

noncomputable def foldTail (n D : ℕ) : ℝ :=
  ∑ k ∈ (Ioc D n).filter (fun k => ¬ 2 ∣ k), directCoeff D k * directValue n k

noncomputable def foldArea (n D : ℕ) : ℝ :=
  ∑ k ∈ (Ioc D n).filter (fun k => ¬ 2 ∣ k),
    directCoeff D k * ((n:ℝ)/k - (1 + eulerMascheroniConstant))

theorem fold_even_cost (n D : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ D) :
    |directTail n D - foldTail n D| ≤ D * (1 + log (n:ℝ)) := by
  unfold directTail foldTail
  rw [← sum_filter_add_sum_filter_not (Ioc D n) (fun k => 2 ∣ k),
    add_sub_cancel_right]
  exact fold_multiple_bound n D 2 hn hd (by decide)

theorem fold_rows (n D : ℕ) :
    foldTail n D =
      (∑ j ∈ Ioc 0 (n/(D+1)), vonMangoldt j *
      (∑ k ∈ (Ioc D (n/j)).filter (fun k => ¬ 2 ∣ k), directCoeff D k)) - foldArea n D := by
  have hsplit : foldTail n D =
      (∑ k ∈ (Ioc D n).filter (fun k => ¬ 2 ∣ k), ∑ j ∈ Ioc 0 (n/k), vonMangoldt j * directCoeff D k) -
        foldArea n D := by
    unfold foldTail foldArea
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [directValue, Chebyshev.psi,Nat.floor_natCast,← sum_mul]
    ring
  rw [hsplit]
  congr 1
  simp_rw [mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.2,z.1⟩) (fun z _ => ⟨z.2,z.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨k,j⟩ h
    obtain ⟨hk,hj⟩ := mem_sigma.mp h
    obtain ⟨hk,hodd⟩ := mem_filter.mp hk
    obtain ⟨hd,_⟩ := mem_Ioc.mp hk
    obtain ⟨hj₀,hj₁⟩ := mem_Ioc.mp hj
    have hb := (Nat.le_div_iff_mul_le (show 0 < k from (Nat.zero_le D).trans_lt hd)).mp hj₁
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hj₀,(Nat.le_div_iff_mul_le (Nat.succ_pos D)).mpr
      ((Nat.mul_le_mul_left j hd).trans hb)⟩,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hd,(Nat.le_div_iff_mul_le hj₀).mpr
        (by rwa [Nat.mul_comm])⟩,hodd⟩⟩
  · rintro ⟨j,k⟩ h
    obtain ⟨hj,hk⟩ := mem_sigma.mp h
    obtain ⟨hk,hodd⟩ := mem_filter.mp hk
    obtain ⟨hd,hk₁⟩ := mem_Ioc.mp hk
    have hj₀ := (mem_Ioc.mp hj).1
    have hb := (Nat.le_div_iff_mul_le hj₀).mp hk₁
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hd,hk₁.trans (Nat.div_le_self _ _)⟩,hodd⟩,
      mem_Ioc.mpr ⟨hj₀,(Nat.le_div_iff_mul_le (show 0 < k from (Nat.zero_le D).trans_lt hd)).mpr
        (by rwa [Nat.mul_comm])⟩⟩
  · rintro ⟨k,j⟩ _; rfl
  · rintro ⟨j,k⟩ _; rfl

end PrimeGeometry.Layers
