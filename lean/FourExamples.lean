import Examples

/-!
# Four spare twos on eight pairs

Generate all cycles from their seeds in the original turn model. Seeds
list the high positions in one-based visit order. The check is independent
of any proposed classification.
-/

namespace PrimeGeometry.FourExamples

open PrimeGeometry.Examples

def orbit : Nat → Word → List Word
  | 0, _ => []
  | k+1, w => w :: orbit k (turn 4 w)

def cycle (k : Nat) (high : List Nat) : List Word :=
  orbit k ((List.range 8).map fun i => high.contains (i+1))

def eight : List (List Word) :=
  [cycle 3 [], cycle 3 [1], cycle 3 [1, 2], cycle 3 [1, 2, 3],
   cycle 5 [3, 4], cycle 5 [4, 5], cycle 5 [1, 4, 5],
   cycle 9 [2, 4, 6],
   cycle 17 [2, 4], cycle 17 [2, 5], cycle 17 [1, 3, 5], cycle 17 [2, 3, 5],
   cycle 59 [2]]

set_option maxRecDepth 4096 in
/-- A whole turn sends each list to its one-step rotation. The permutation
    check ensures the lists together use every legal start exactly once. -/
theorem eight_spectrum :
    (starts 8 4).length = 163 ∧
    eight.map List.length = [3, 3, 3, 3, 5, 5, 5, 9, 17, 17, 17, 17, 59] ∧
    (∀ c ∈ eight, c.map (turn 4) = c.drop 1 ++ c.take 1) ∧
    eight.flatten.Perm (starts 8 4) := by
  decide

/-- No word repeats within or across cycles, so each listed period is least. -/
theorem eight_exact :
    eight.flatten.Nodup ∧
    ∀ w, w ∈ eight.flatten ↔ w.length = 8 ∧ w.count true ≤ 4 := by
  have p := eight_spectrum.2.2.2
  exact ⟨p.nodup_iff.mpr (starts_nodup 8 4), fun w => p.mem_iff.trans (mem_starts 8 4 w)⟩

end PrimeGeometry.FourExamples
