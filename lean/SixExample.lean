import TenExample

/-!
# Twelve pairs and six spare twos

Each seed gives the one-based positions of the high choices. Compute the
whole list from the original turn rule, including its closing edge. A
permutation check using the proved radix regrouping from TenExample
certifies that the lists cover all legal starts without repetition.
-/

namespace PrimeGeometry.SixExample

open PrimeGeometry.Examples
open PrimeGeometry.TenExample (radix radix_perm)

def orbit : Nat → Word → List Word
  | 0, _ => []
  | k+1, w => w :: orbit k (turn 6 w)

def cycle (k : Nat) (high : List Nat) : List Word :=
  orbit k ((List.range 12).map fun i => high.contains (i+1))

def twelve : List (List Word) :=
  [cycle 3 [], cycle 3 [1], cycle 3 [1, 2],
   cycle 3 [1, 2, 3], cycle 3 [1, 2, 3, 4], cycle 3 [1, 2, 3, 4, 5],
   cycle 5 [4, 5, 6], cycle 5 [5, 6, 7], cycle 5 [1, 5, 6, 7],
   cycle 5 [6, 7, 8], cycle 5 [1, 6, 7, 8], cycle 5 [1, 2, 6, 7, 8],
   cycle 7 [3, 4, 7, 8], cycle 7 [3, 4, 8, 9], cycle 7 [4, 5, 8, 9],
   cycle 7 [1, 4, 5, 8, 9], cycle 13 [3, 4], cycle 13 [4, 5],
   cycle 13 [1, 4, 5], cycle 13 [3, 4, 5], cycle 13 [1, 2, 5, 6],
   cycle 13 [1, 4, 5, 6], cycle 13 [1, 2, 3, 6, 7], cycle 13 [1, 2, 5, 6, 7],
   cycle 13 [2, 4, 6, 8, 10], cycle 25 [2, 4, 6, 8], cycle 25 [2, 4, 6, 9],
   cycle 25 [2, 4, 7, 9], cycle 25 [2, 5, 7, 9], cycle 25 [1, 3, 5, 7, 9],
   cycle 25 [2, 3, 5, 7, 9], cycle 25 [2, 4, 5, 7, 9], cycle 25 [2, 4, 6, 7, 9],
   cycle 25 [2, 4, 7, 10], cycle 25 [2, 3, 5, 7, 10], cycle 29 [2, 4, 6],
   cycle 29 [2, 4, 7], cycle 29 [2, 5, 7], cycle 29 [1, 3, 5, 7],
   cycle 29 [2, 3, 5, 7], cycle 29 [2, 4, 5, 7], cycle 29 [2, 4, 8],
   cycle 29 [2, 5, 8], cycle 29 [2, 3, 5, 8], cycle 29 [2, 4, 5, 8],
   cycle 29 [2, 6, 8], cycle 29 [2, 3, 6, 8], cycle 29 [1, 2, 4, 6, 8],
   cycle 29 [1, 3, 4, 6, 8], cycle 29 [2, 3, 4, 6, 8], cycle 29 [1, 3, 5, 6, 8],
   cycle 29 [2, 3, 5, 6, 8], cycle 29 [2, 4, 5, 6, 8], cycle 29 [2, 5, 9],
   cycle 29 [2, 3, 5, 9], cycle 29 [2, 6, 9], cycle 31 [2, 4],
   cycle 31 [2, 5], cycle 31 [1, 3, 5], cycle 31 [2, 3, 5],
   cycle 31 [2, 6], cycle 31 [2, 3, 6], cycle 31 [1, 2, 4, 6],
   cycle 31 [1, 3, 4, 6], cycle 31 [2, 3, 4, 6], cycle 31 [2, 7],
   cycle 31 [2, 3, 7], cycle 31 [2, 3, 4, 7], cycle 31 [1, 2, 3, 5, 7],
   cycle 31 [1, 2, 4, 5, 7], cycle 31 [1, 3, 4, 5, 7], cycle 31 [2, 3, 4, 5, 7],
   cycle 37 [3, 4, 6, 8], cycle 37 [2, 5, 6, 8], cycle 37 [3, 5, 6, 8],
   cycle 37 [4, 5, 7, 9], cycle 37 [1, 4, 5, 7, 9], cycle 37 [2, 6, 7, 9],
   cycle 37 [1, 3, 6, 7, 9], cycle 37 [4, 6, 7, 9], cycle 37 [1, 4, 6, 7, 9],
   cycle 39 [3, 4, 6], cycle 39 [2, 5, 6], cycle 39 [3, 5, 6],
   cycle 39 [3, 4, 7], cycle 39 [4, 5, 7], cycle 39 [1, 4, 5, 7],
   cycle 39 [3, 4, 5, 7], cycle 39 [2, 6, 7], cycle 39 [3, 6, 7],
   cycle 39 [2, 3, 6, 7], cycle 39 [1, 4, 6, 7], cycle 39 [3, 4, 6, 7],
   cycle 161 [2]]

def periods : List Nat :=
  List.replicate 6 3 ++
  List.replicate 6 5 ++
  List.replicate 4 7 ++
  List.replicate 9 13 ++
  List.replicate 10 25 ++
  List.replicate 21 29 ++
  List.replicate 16 31 ++
  List.replicate 9 37 ++
  List.replicate 12 39 ++
  List.replicate 1 161

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem cycles_close :
    ∀ c ∈ twelve, c.map (turn 6) = c.drop 1 ++ c.take 1 := by
  decide +kernel

theorem lengths : twelve.map List.length = periods := by decide +kernel

theorem legal_count : (starts 12 6).length = 2510 := by decide +kernel

theorem complete : twelve.flatten.Perm (starts 12 6) := by
  have h : radix 12 0 twelve.flatten = starts 12 6 := by decide +kernel
  have perm := (radix_perm 12 0 twelve.flatten).symm
  rw [h] at perm
  exact perm

/-- Every word occurs once across all lists, so no cycle returns early. -/
theorem twelve_exact :
    twelve.flatten.Nodup ∧
    ∀ w, w ∈ twelve.flatten ↔ w.length = 12 ∧ w.count true ≤ 6 :=
  ⟨complete.nodup_iff.mpr (starts_nodup 12 6),
   fun w => complete.mem_iff.trans (mem_starts 12 6 w)⟩

/-- The 94 cycles use every one of the 2,510 starts. -/
theorem twelve_spectrum :
    (starts 12 6).length = 2510 ∧ twelve.length = 94 ∧
    twelve.map List.length = periods ∧
    (∀ c ∈ twelve, c.map (turn 6) = c.drop 1 ++ c.take 1) ∧
    twelve.flatten.Perm (starts 12 6) :=
  ⟨legal_count, by decide, lengths, cycles_close, complete⟩

end PrimeGeometry.SixExample
