import Examples

/-!
# Three spare twos on seven and eight pairs

All seeds below list the high positions in **one-based visit order**.
We evaluate the original turn, without a predicted formula for its action.
A permutation proof compares the concatenated cycles to the full list of
legal starts. Since `starts_nodup` holds, this rules out any repetition
within or across cycles, so each listed length is a first return.
-/

namespace PrimeGeometry.ThreeExamples

open PrimeGeometry.Examples

def seed (n : Nat) (high : List Nat) : Word :=
  (List.range n).map fun i => high.contains (i+1)

def orbit : Nat → Word → List Word
  | 0, _ => []
  | k+1, w => w :: orbit k (turn 3 w)

/-- A turn advances one place in each list, including the closing edge. -/
abbrev Covers (n : Nat) (cycles : List (List Word)) : Prop :=
  (∀ c ∈ cycles, c.map (turn 3) = c.drop 1 ++ c.take 1) ∧
  cycles.flatten.Perm (starts n 3)

theorem Covers.exact {n : Nat} {cycles : List (List Word)} (p : Covers n cycles) :
    cycles.flatten.Nodup ∧
    ∀ w, w ∈ cycles.flatten ↔ w.length = n ∧ w.count true ≤ 3 :=
  ⟨p.2.nodup_iff.mpr (starts_nodup n 3),
   fun w => p.2.mem_iff.trans (mem_starts n 3 w)⟩

def seven : List (List Word) :=
  [orbit 8 (seed 7 [2, 4]), orbit 8 (seed 7 [2, 5]),
   orbit 10 (seed 7 []), orbit 38 (seed 7 [2])]

def eight : List (List Word) :=
  [orbit 3 (seed 8 [3, 6]),
   orbit 9 (seed 8 [2, 4]), orbit 9 (seed 8 [2, 5]), orbit 9 (seed 8 [3, 5]),
   orbit 11 (seed 8 []),
   orbit 13 (seed 8 [2]), orbit 13 (seed 8 [3]),
   orbit 13 (seed 8 [1, 3]), orbit 13 (seed 8 [2, 3])]

theorem seven_spectrum :
    (starts 7 3).length = 64 ∧ seven.map List.length = [8, 8, 10, 38] ∧
    Covers 7 seven := by
  decide

theorem eight_spectrum :
    (starts 8 3).length = 93 ∧ eight.map List.length = [3, 9, 9, 9, 11, 13, 13, 13, 13] ∧
    Covers 8 eight := by
  decide

/-- The only possible single hidden bit is 1 when two visible bits are high.
    Check that all three ones are isolated, including across the join. -/
def isolated (w : Word) : Bool :=
  let ring := w ++ [w.count true == 2]
  let adjacent := ring.zip (ring.drop 1 ++ ring.take 1)
  ring.count true == 3 && !(adjacent.any fun pair => pair.1 && pair.2)

/-- All n-bit windows of three consecutive ones and n zeros, read cyclically. -/
def tripleWindows (n : Nat) : List Word :=
  let ring := [true, true, true] ++ List.replicate n false
  (List.range (n + 3)).map fun i => ((ring ++ ring).drop i).take n

/-- Check both membership tests on every word, including the other steps
    of each cycle. A residual word belongs to neither ring family. -/
abbrev Split (n : Nat) (cycles : List (List Word)) (a b : Nat) : Prop :=
  (∀ w ∈ (cycles.take a).flatten, isolated w = true ∧ w ∉ tripleWindows n) ∧
  (∀ w ∈ ((cycles.drop a).take b).flatten, isolated w = false ∧ w ∈ tripleWindows n) ∧
  (∀ w ∈ (cycles.drop (a + b)).flatten, isolated w = false ∧ w ∉ tripleWindows n)

/-- Two isolated cycles, one triple cycle and the 38-cycle left over. -/
theorem seven_split : Split 7 seven 2 1 := by decide

/-- Four isolated cycles, one triple cycle and four residual 13-cycles. -/
theorem eight_split : Split 8 eight 4 1 := by decide

end PrimeGeometry.ThreeExamples
