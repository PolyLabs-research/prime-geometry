module

public import OverlapCriterion
public import OverlapDepth
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Moving the remaining comparisons into regions of increasing overlap

With L = 1 + ⌊log m⌋, remove all copies with indices 2 through 5L−1.
The cost is still within m log² m. Every row of every remaining copy
belongs to at least 2L of the original intervals.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real

noncomputable def overlapLevel (m : ℕ) : ℕ := ⌊log (m:ℝ)⌋₊ + 1

noncomputable def overlapCut (m : ℕ) : ℕ := 5 * overlapLevel m - 1

/-- The multiplicity is for the original family, before changing weights. -/
theorem overlap_growing_coverage {m d j : ℕ} (hd : overlapCut m < d)
    (hj : 0 < j) (hu : j ≤ m^2/d/3) :
    j ≤ m^2/(15 * overlapLevel m) ∧
    2 * overlapLevel m ≤ (Ioc (m^2/j/5) (m^2/j/3)).card := by
  have hL : 0 < overlapLevel m := Nat.succ_pos _
  unfold overlapCut at hd
  rw [Nat.div_div_eq_div_mul] at hu
  have hle : j ≤ m^2/(15 * overlapLevel m) :=
    hu.trans (Nat.div_le_div_left (by omega) (by omega))
  have hq : 15 * overlapLevel m ≤ m^2/j := by
    rw [Nat.le_div_iff_mul_le hj, mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 15 * overlapLevel m)).mp hle
  rw [Nat.card_Ioc]
  exact ⟨hle, by omega⟩

private theorem extract_tail (g b : ℕ → ℝ) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h₁ : b 1 = 1) (hb : ∀ d, 2 ≤ d → d ≤ k → b d = 0) :
    ∑ i ∈ range n, b (i+1) * g (n/(i+1)) =
      g n + ∑ d ∈ Ioc k n, b d * g (n/d) := by
  rw [← sum_range_add_sum_Ico _ hn, sum_range_one, Nat.zero_add, h₁, Nat.div_one, one_mul]
  congr 1
  rw [sum_Ico_add' (fun d => b d * g (n/d)) 1 n 1,
    show Ico (1+1) (n+1) = Ioc 1 n by ext; simp; omega]
  symm
  refine sum_subset (Ioc_subset_Ioc_left hk) ?_
  intro d hd hd'
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hd
  have hdk : d ≤ k := le_of_not_gt fun h => hd' (mem_Ioc.mpr ⟨h,hhi⟩)
  rw [hb d hlo hdk, zero_mul]

theorem overlapCut_bound (m : ℕ) (hm : 2 ≤ m) :
    (overlapCut m : ℝ) ≤ 15 * log (m:ℝ) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 1/2 ≤ log (m:ℝ) := by linarith [log_two_gt_d9, log_le_log (by norm_num) hm']
  calc
    _ ≤ ((5 * overlapLevel m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ 1
    _ ≤ _ := by
      unfold overlapLevel
      push_cast
      linarith [Nat.floor_le (show 0 ≤ log (m:ℝ) by linarith)]

/-- Only denominators strictly above the moving cutoff occur. -/
noncomputable def growingTail (m : ℕ) : ℝ :=
  ∑ d ∈ Ioc (overlapCut m) (m^2), depthWeight (overlapCut m) d * tilted thetaError (m^2/d)

/-- There is a single constant for the entire sequence of increasing depths. -/
theorem overlap_growing_error :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, 2 ≤ m →
      |tilted thetaError (m^2) + growingTail m| ≤ B * (m * log (m:ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := depthWeight_bound
  refine ⟨450*C, by positivity, fun m hm => ?_⟩
  have hk : 1 ≤ overlapCut m := by unfold overlapCut overlapLevel; omega
  have hn : 1 ≤ m^2 := by exact Nat.one_le_pow 2 m (by omega)
  obtain ⟨h₁,hb,_,hs⟩ := h (overlapCut m) hk
  have he := hs (m^2)
  rw [extract_tail _ _ _ _ hn hk h₁ hb, Nat.cast_pow, sqrt_sq (by positivity)] at he
  refine he.trans ?_
  calc
    _ ≤ (15 * log (m:ℝ))^2 * C * (2 * m) := by
      gcongr
      · exact overlapCut_bound m hm
      · linarith [show (2:ℝ) ≤ m by exact_mod_cast hm]
    _ = _ := by ring

/-- Only a signed sum of comparisons on increasingly overlapped rows remains. -/
theorem overlap_growing_iff_RH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
      |growingTail m| ≤ C * (m * log (m:ℝ)^2)) ↔ RiemannHypothesis := by
  obtain ⟨B,hB,h⟩ := overlap_growing_error
  exact overlap_transfer growingTail hB h

end PrimeGeometry.Layers
