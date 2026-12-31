import FiveExamples

/-!
# Ten pairs and five spare twos

The 24 lists start at explicit seeds, specified by their high positions
in one-based visit order. We compute each subsequent word with the original
turn rule. To check the 638 words efficiently, regroup them by bit position
and compare with the list of all legal starts. The permutation lemma below
proves that regrouping preserves multiplicity.
-/

namespace PrimeGeometry.TenExample

open PrimeGeometry.Examples PrimeGeometry.FiveExamples

def ten : List (List Word) :=
  let c := cycle 10
  [c 3 [], c 3 [1], c 3 [1, 2], c 3 [1, 2, 3], c 3 [1, 2, 3, 4],
   c 7 [2, 5, 8], c 7 [2, 3, 5, 8], c 11 [2, 4, 6, 8],
   c 21 [2, 4, 6], c 21 [2, 4, 7], c 21 [2, 5, 7],
   c 21 [1, 3, 5, 7], c 21 [2, 3, 5, 7], c 21 [2, 4, 5, 7],
   c 28 [3, 4], c 28 [4, 5],
   c 31 [3, 4, 6], c 31 [4, 5, 7], c 31 [1, 4, 5, 7],
   c 52 [2], c 52 [1, 3],
   c 73 [2, 4], c 73 [2, 5], c 73 [2, 6]]

set_option maxRecDepth 8192

theorem cycles_close :
    (∀ c ∈ ten, c.map (turn 5) = c.drop 1 ++ c.take 1) := by
  decide

theorem lengths :
    ten.map List.length = [3, 3, 3, 3, 3, 7, 7, 11, 21, 21, 21, 21, 21, 21,
      28, 28, 31, 31, 31, 52, 52, 73, 73, 73] := by
  decide

theorem legal_count : (starts 10 5).length = 638 := by decide

/-- Group words by their k bits starting at index i (zero-based). At
    each pass, keep the relative order within each of the two groups. -/
def radix : Nat → Nat → List Word → List Word
  | 0, _, ws => ws
  | k+1, i, ws =>
    let xs := radix k (i+1) ws
    let low := fun w : Word => !w.getD i false
    xs.filter low ++ xs.filter (fun w => !low w)

theorem radix_perm (k i : Nat) (ws : List Word) : (radix k i ws).Perm ws := by
  induction k generalizing i with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rw [radix]
    exact (List.filter_append_perm _ _).trans (ih (i + 1))

theorem complete : ten.flatten.Perm (starts 10 5) := by
  have h : radix 10 0 ten.flatten = starts 10 5 := by decide
  have permutation := (radix_perm 10 0 ten.flatten).symm
  rw [h] at permutation
  exact permutation

/-- Each list closes after its stated number of turns. Together the lists
    contain exactly the legal starts, with no word occurring twice, so
    every listed length is a least period. -/
theorem ten_spectrum :
    (starts 10 5).length = 638 ∧
    ten.map List.length = [3, 3, 3, 3, 3, 7, 7, 11, 21, 21, 21, 21, 21, 21,
      28, 28, 31, 31, 31, 52, 52, 73, 73, 73] ∧
    Covers 10 ten :=
  ⟨legal_count, lengths, cycles_close, complete⟩

theorem ten_exact :
    ten.flatten.Nodup ∧
    ∀ w, w ∈ ten.flatten ↔ w.length = 10 ∧ w.count true ≤ 5 :=
  Covers.exact ten_spectrum.2.2

end PrimeGeometry.TenExample
