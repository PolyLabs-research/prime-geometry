module

public import RowEven
public import RowCost

/-!
# Removing the first rows and all even indices
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset
open ArithmeticFunction (vonMangoldt)

noncomputable def rowOdd (n D H : ℕ) : ℝ :=
  ∑ j ∈ (Ioc H (n/(D+1))).filter (fun j => ¬ 2 ∣ j), vonMangoldt j * rowCentred D (n/j)

theorem row_discard (n D H : ℕ) (hd : 1 ≤ D) (hn : 2*(D+1) ≤ n) :
    |rowSum n D - rowOdd n D H| ≤
      198 * ((D:ℝ)+1) * H + 33 * ((D:ℝ)+1) * log (n:ℝ) := by
  let J := n/(D+1)
  let f (j : ℕ) := vonMangoldt j * rowCentred D (n/j)
  have hj : 1 ≤ J := Nat.div_pos (by omega) (by omega)
  have hsplit : rowSum n D - rowOdd n D H =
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
    refine le_trans ?_ (row_initial n D H hd)
    exact sum_le_sum_of_subset_of_nonneg
      (fun _ hj => mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1, (mem_Ioc.mp hj).2.trans (min_le_left _ _)⟩)
      (fun _ _ _ => abs_nonneg _)
  · apply (abs_sum_le_sum_abs _ _).trans
    have hl := log_le_log (show (0:ℝ) < J by positivity)
      (Nat.cast_le.mpr (show J ≤ n from Nat.div_le_self _ _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (show 0 ≤ 33 * ((D:ℝ)+1) by positivity))
    refine le_trans ?_ (row_even_weighted J hj (fun j => rowCentred D (n/j))
      (33 * ((D:ℝ)+1)) (by positivity) (fun _ _ _ => row_centred_bound _ _ hd))
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
    intro j hj'
    simp only [mem_filter,mem_Ioc] at hj' ⊢
    omega

theorem row_odd_cost (n D H : ℕ) (hd : 1 ≤ D) (hn : 2*(D+1) ≤ n) :
    |directTail n D - rowOdd n D H| ≤
      ((D:ℝ)+1) * (131 + 164 * log (n:ℝ) + 198 * H) := by
  refine (abs_sub_le _ (rowSum n D) _).trans ?_
  linarith only [row_cost_bound n D hd hn,row_discard n D H hd hn]

end PrimeGeometry.Layers
