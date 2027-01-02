module

public import FoldCentre

/-!
# Cost of retaining both odd axes
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

theorem fold_sum_bound (n D : ℕ) (hd : 1 ≤ D) (hn : 6*(D*2+1) ≤ n) :
    |directTail n D - foldSum n D| ≤ ((D:ℝ)+1) * (4000 + 1000 * log (n:ℝ)) := by
  have hf (a : ℝ) (d : ℕ) (hp : 1 ≤ d) (hu : 2*d ≤ n) :
      |a * (foldLog n d - (n:ℝ)/(2*d) * (log (2*(n:ℝ)/d) - 1))| ≤
        |a| * (8 + 2*log (n:ℝ)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (fold_log_bound n d hp hu) (abs_nonneg _)
  have h₁ := hf (foldFirst D) (D*2+1) (by omega) (by omega)
  have h₂ := hf (foldSecond D) (3*(D*2+1)) (by omega) (by omega)
  have h₃ := fold_area n D hd (by omega)
  change |foldArea n D - _| ≤ _ at h₃
  have hl := log_natCast_nonneg n
  have hp : 1 ≤ n := by omega
  have he := fold_log_cancel (D*2+1) n (foldSlope D) (foldMoment D) (by omega) (by positivity)
  change foldFirst D * _ + foldSecond D * _ = _ at he
  have hc := mul_le_mul_of_nonneg_right (fold_coefficient_cost D hd)
    (show 0 ≤ 8 + 2*log (n:ℝ) by positivity)
  push_cast at h₁ h₂ he
  have ha := fold_even_cost n D hp hd
  have hb := fold_exact n D
  rw [abs_le] at h₁ h₂ h₃ ha ⊢
  constructor <;> linarith only [h₁,h₂,h₃,hc,he,ha,hb,hl,Nat.cast_nonneg (α := ℝ) D,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hl]

theorem fold_initial (n D H : ℕ) (hd : 1 ≤ D) :
    (∑ j ∈ Ioc 0 H, |vonMangoldt j * foldWeight D (n/j)|) ≤
      5916 * ((D:ℝ)+1) * H := by
  calc
    _ ≤ ∑ j ∈ Ioc 0 H, vonMangoldt j * (986 * ((D:ℝ)+1)) := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_mul_of_nonneg_left (fold_weight_bound D _ hd) vonMangoldt_nonneg
    _ = Chebyshev.psi H * (986 * ((D:ℝ)+1)) := by
      rw [← sum_mul,Chebyshev.psi,Nat.floor_natCast]
    _ ≤ (6 * H) * (986 * ((D:ℝ)+1)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
      push_cast
      linarith [log_two_lt_d9]
    _ = _ := by ring

noncomputable def foldOdd (n D H : ℕ) : ℝ :=
  ∑ j ∈ (Ioc H (n/(D+1))).filter (fun j => ¬ 2 ∣ j), vonMangoldt j * foldWeight D (n/j)

theorem fold_discard (n D H : ℕ) (hd : 1 ≤ D) (hn : 2*(D+1) ≤ n) :
    |foldSum n D - foldOdd n D H| ≤
      5916 * ((D:ℝ)+1) * H + 986 * ((D:ℝ)+1) * log (n:ℝ) := by
  let J := n/(D+1)
  let f (j : ℕ) := vonMangoldt j * foldWeight D (n/j)
  have hj : 1 ≤ J := Nat.div_pos (by omega) (by omega)
  have hsplit : foldSum n D - foldOdd n D H =
      (∑ j ∈ Ioc 0 (min H J), f j) + ∑ j ∈ (Ioc H J).filter (fun j => 2 ∣ j), f j := by
    have he : Ioc (min H J) J = Ioc H J := by ext; simp; omega
    change (∑ j ∈ Ioc 0 J, f j) - (∑ j ∈ (Ioc H J).filter (fun j => ¬ 2 ∣ j), f j) = _
    rw [← sum_Ioc_consecutive f (Nat.zero_le (min H J)) (min_le_right H J),he,
      ← sum_filter_add_sum_filter_not (Ioc H J) (fun j => 2 ∣ j) f]
    abel
  rw [hsplit]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ (fold_initial n D H hd)
    exact sum_le_sum_of_subset_of_nonneg
      (fun _ hj => mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1, (mem_Ioc.mp hj).2.trans (min_le_left _ _)⟩)
      (fun _ _ _ => abs_nonneg _)
  · apply (abs_sum_le_sum_abs _ _).trans
    have hl := log_le_log (show (0:ℝ) < J by positivity)
      (Nat.cast_le.mpr (show J ≤ n from Nat.div_le_self _ _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (show 0 ≤ 986 * ((D:ℝ)+1) by positivity))
    refine le_trans ?_ (row_even_weighted J hj (fun j => foldWeight D (n/j))
      (986 * ((D:ℝ)+1)) (by positivity) (fun _ _ _ => fold_weight_bound _ _ hd))
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
    intro j hj'
    simp only [mem_filter,mem_Ioc] at hj' ⊢
    omega

theorem fold_odd_cost (n D L : ℕ) (hd : 1 ≤ D) (hn : 6*(D*2+1) ≤ n) :
    |directTail n D - foldOdd n D L| ≤
      ((D:ℝ)+1) * (4000 + 1986 * log (n:ℝ) + 5916 * L) := by
  refine (abs_sub_le _ (foldSum n D) _).trans ?_
  linarith only [fold_sum_bound n D hd hn, fold_discard n D L hd (by omega)]

end PrimeGeometry.Layers
