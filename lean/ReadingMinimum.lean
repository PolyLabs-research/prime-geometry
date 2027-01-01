import ReadingCuts
import ReadingHeight
import ReadingJump
import ReadingJumpUpper
import ReadingCounts
import ReadingSlopes
import ReadingStable

/-!
# Exact readings and the effect of height

At surplus 15, moving from 15 rows to 16 makes one target easier
and a second one harder to identify. Both are instances of infinite
families. ReadingCuts.minimum_iff gives the general cut test.
-/

namespace PrimeGeometry.Squares.ReadingMinimum

open ReadingSharp Readings ReadingWindows

variable {a b k g : Nat} {H V xs : List Nat}

/-- With at least two raises, use zero, each distinct raise, and
    one cap in each repeat window. -/
theorem sufficient (fit : H.sum+V.sum ≤ k) (many : 2 ≤ H.length)
    (ph : ∀ x ∈ H, 0 < x) (pv : ∀ x ∈ V, 0 < x)
    (valid : ∀ i ∈ xs, i ≤ k) (early : 0 :: H ⊆ xs) (late : Covers k V xs) :
    Identifies k H V xs := by
  refine ⟨valid, ?_⟩
  intro h v cost a b eq
  obtain ⟨left, total⟩ := ReadingRaises.multiple fit ph many cost a
    (fun _ m => eq _ (early m))
  exact ⟨left, ReadingWindows.sufficient fit pv valid late left.sum_nat total b eq⟩

theorem four_positions (ha : 2 ≤ a) (hb : 2 ≤ b) (fit : 2*a+2*b+1 ≤ k) :
    Identifies k [a,a] [b,b+1] [0,a,k-b-1,k-1] := by
  apply sufficient (by simp; omega) (by simp) (by simp; omega)
    (by simp; omega) (by simp; omega) (by simp [List.cons_subset])
  rintro ⟨x,y⟩ win
  rcases win with gap | ⟨eq, forced⟩ | ⟨eq, twin⟩
  · refine ⟨k-1, by simp, ?_⟩
    simp [Gap, Support] at gap
    simp only [Contains]
    omega
  · simp only [Forced,Support,List.mem_cons,List.not_mem_nil,or_false] at forced
    simp only at eq
    rcases forced with ⟨rfl | rfl, many | near⟩
    all_goals first | omega | simp at many
  · refine ⟨k-b-1, by simp, ?_⟩
    simp only [Twins, List.mem_cons, List.not_mem_nil, or_false] at twin
    simp only [Contains]
    simp only at eq
    omega

/-- The exact transition for a pair of equal raises and a pair
    of consecutive repeats, at every permitted height. -/
theorem threshold (ha : 2 ≤ a) (hb : 2 ≤ b) (height : k = 2*a+2*b+1+g) :
    Minimum k [a,a] [b,b+1] (if a ≤ b+2+g then 4 else 3) := by
  refine ⟨?_, fun _ id => ReadingJump.lower ha hb height id⟩
  split
  · exact ⟨_, four_positions ha hb (by omega), rfl⟩
  · exact ⟨_, ReadingJumpUpper.three_positions ha hb height (by omega), rfl⟩

/-- Same surplus and height change, opposite movements of the minimum. -/
theorem opposite :
    Minimum 15 [1] [14] 3 ∧ Minimum 16 [1] [14] 2 ∧
    Minimum 15 [5,5] [2,3] 3 ∧ Minimum 16 [5,5] [2,3] 4 := by
  exact ⟨ReadingHeight.tight (d := 14) (by decide), ReadingHeight.slack (by decide) (by decide),
    threshold (a := 5) (b := 2) (g := 0) (by decide) (by decide) rfl,
    threshold (a := 5) (b := 2) (g := 1) (by decide) (by decide) rfl⟩

end PrimeGeometry.Squares.ReadingMinimum
