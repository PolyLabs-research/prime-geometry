import Examples

/-!
# Five spare twos and the full-budget case

At full budget every choice flips. For larger grids with five spare
twos, generate candidate orbits from seeds and check them by the original
turn rule. Comparing their concatenation to the full list of legal starts
certifies coverage, disjointness and least periods.
-/

namespace PrimeGeometry.FiveExamples

open PrimeGeometry.Examples

/-- Enough free twos to raise every remaining low choice prevents any block. -/
theorem sweep_full (w : Word) (f : Nat) (enough : w.length ≤ f + w.count true) :
    sweep f w = w.map Bool.not := by
  induction w generalizing f with
  | nil => rfl
  | cons x xs ih =>
    have bound := List.count_le_length (a := true) (l := xs)
    cases x <;> simp at enough
    · cases f with
      | zero => omega
      | succ f => simp [sweep, ih f (by omega)]
    · simp [sweep, ih (f + 1) (by omega)]

theorem turn_full (n : Nat) (w : Word) (size : w.length = n) :
    turn n w = w.map Bool.not := by
  unfold turn
  apply sweep_full
  omega

/-- Each nonempty word has exact period two when the budget equals its length. -/
theorem full_period (n : Nat) (w : Word) (size : w.length = n) (pos : 0 < n) :
    turn n w ≠ w ∧ turn n (turn n w) = w := by
  rw [turn_full n w size, turn_full n _ (by simpa using size)]
  constructor
  · cases w with
    | nil => simp at size; omega
    | cons x xs => cases x <;> simp
  · simp [List.map_map, Function.comp_def]

def orbit : Nat → Word → List Word
  | 0, _ => []
  | k+1, w => w :: orbit k (turn 5 w)

/-- Use a leading zero to select one candidate seed per two-cycle.
    The permutation test below also checks that the selection is exhaustive. -/
def pairs (n : Nat) : List (List Word) :=
  ((starts n 5).filter (fun w => w.head? == some false && turn 5 (turn 5 w) == w)).map
    (orbit 2)

/-- The seed lists the high positions in one-based visit order. -/
def cycle (n k : Nat) (high : List Nat) : List Word :=
  orbit k ((List.range n).map fun i => high.contains (i+1))

def six : List (List Word) :=
  pairs 6 ++ [cycle 6 11 []]

def eight : List (List Word) :=
  pairs 8 ++
  [cycle 8 13 [], cycle 8 13 [3, 4], cycle 8 13 [4, 5],
   cycle 8 33 [2], cycle 8 33 [1, 3],
   cycle 8 41 [2, 4], cycle 8 41 [2, 5]]

abbrev Covers (n : Nat) (cycles : List (List Word)) : Prop :=
  (∀ c ∈ cycles, c.map (turn 5) = c.drop 1 ++ c.take 1) ∧
  cycles.flatten.Perm (starts n 5)

theorem Covers.exact {n : Nat} {cycles : List (List Word)} (p : Covers n cycles) :
    cycles.flatten.Nodup ∧
    ∀ w, w ∈ cycles.flatten ↔ w.length = n ∧ w.count true ≤ 5 :=
  ⟨p.2.nodup_iff.mpr (starts_nodup n 5),
   fun w => p.2.mem_iff.trans (mem_starts n 5 w)⟩

/-- Six pairs give 26 two-cycles and one 11-cycle. -/
theorem six_spectrum :
    (starts 6 5).length = 63 ∧
    six.map List.length = List.replicate 26 2 ++ [11] ∧
    Covers 6 six := by
  decide

set_option maxRecDepth 4096 in
/-- Eight pairs give 16 two-cycles and seven longer cycles. -/
theorem eight_spectrum :
    (starts 8 5).length = 219 ∧
    eight.map List.length = List.replicate 16 2 ++ [13, 13, 13, 33, 33, 41, 41] ∧
    Covers 8 eight := by
  decide

end PrimeGeometry.FiveExamples
