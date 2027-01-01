module

public import OverlapExpansion
public import OverlapGrowing

/-!
# Row support after removing an increasing number of comparisons

At height m² the retained denominators start at 5L, where L is the
overlap level. They can meet only rows with quotient at least 15L.
On those rows every contributing denominator exceeds one, so the
original depth weights already vanish on the discarded denominators.
-/

public section

namespace PrimeGeometry.Layers

open Finset

/-- Read the moving tail row by row, using only the rows with at least
twice the chosen level of overlap. -/
theorem growingTail_rows (m : ℕ) (hm : 2 ≤ m) :
    growingTail m = ∑ j ∈ Ioc 0 (m^2/(15*overlapLevel m)),
      rowWeight (depthWeight (overlapCut m)) (m^2/j) * (thetaError j - thetaError (j-1)) := by
  let b (d : ℕ) := if overlapCut m < d then depthWeight (overlapCut m) d else 0
  have hL : 0 < overlapLevel m := Nat.succ_pos _
  have hk : 1 ≤ overlapCut m := by unfold overlapCut; omega
  have hn : 1 ≤ m^2 := Nat.one_le_pow 2 m (by omega)
  have hzero : thetaError 0 = 0 := by simp [thetaError, Chebyshev.theta_zero]
  have htail : growingTail m = ∑ i ∈ range (m^2), b (i+1) * tilted thetaError (m^2/(i+1)) := by
    have hb : b 1 = 0 := ite_eq_right (not_lt.mpr hk)
    rw [← sum_range_add_sum_Ico _ hn, sum_range_one, Nat.zero_add, hb, zero_mul, zero_add,
      sum_Ico_add' (fun d => b d * tilted thetaError (m^2/d)) 1 (m^2) 1]
    simp only [b, ite_mul, zero_mul, ← sum_filter]
    have he : (Ico (1+1) (m^2+1)).filter (fun d => overlapCut m < d) =
        Ioc (overlapCut m) (m^2) := by
      ext d
      simp only [mem_filter, mem_Ico, mem_Ioc]
      omega
    rw [he, growingTail]
  rw [htail, weighted_rows b thetaError hzero]
  have hpos : 0 < 15 * overlapLevel m := by omega
  have hquot (j : ℕ) (hj : 0 < j) :
      j ≤ m^2/(15*overlapLevel m) ↔ 15*overlapLevel m ≤ m^2/j := by
    rw [Nat.le_div_iff_mul_le hpos, Nat.le_div_iff_mul_le hj, mul_comm j]
  calc
    _ = ∑ j ∈ Ioc 0 (m^2/(15*overlapLevel m)),
        rowWeight b (m^2/j) * (thetaError j - thetaError (j-1)) := by
      symm
      refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self _ _)) ?_
      intro j hj hj'
      have hp := (mem_Ioc.mp hj).1
      have hq : m^2/j < 15*overlapLevel m :=
        lt_of_not_ge fun h => hj' (mem_Ioc.mpr ⟨hp, (hquot j hp).mpr h⟩)
      suffices rowWeight b (m^2/j) = 0 by rw [this, zero_mul]
      refine sum_eq_zero fun d hd => ?_
      have hu := (mem_Ioc.mp hd).2
      have hb : b d = 0 := ite_eq_right (by unfold overlapCut; omega)
      rw [hb, zero_mul]
    _ = _ := by
      obtain ⟨_,_,h⟩ := depthWeight_bound
      have hz := (h _ hk).2.1
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hp,hu⟩ := mem_Ioc.mp hj
      have hq := (hquot j hp).mp hu
      congr 1
      refine sum_congr rfl fun d hd => ?_
      have hl := (mem_Ioc.mp hd).1
      have hb : b d = depthWeight (overlapCut m) d := by
        unfold b
        split
        · rfl
        · exact (hz d (by omega) (by omega)).symm
      rw [hb]

end PrimeGeometry.Layers
