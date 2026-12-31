import Probe

/-!
# Visiting and probing a pair of adjacent bits

The actual visit swaps an input pair of bits 10 into 01 without changing
the supply. A probe has a capacity bound and may instead miss the pickup
on the first bit. These two operations use different update rules.
-/

namespace PrimeGeometry.Elimination

open PrimeGeometry.Probe

/-- Visit the given bits in order, recording emissions and remaining supply. -/
def process (f : Nat) : List Bool → List Bool × Nat
  | [] => ([], f)
  | x :: xs =>
    let (y, g) := visit f x
    let (ys, h) := process g xs
    (y :: ys, h)

/-- A 10 always emits 01. The first bit releases a two for the second bit. -/
theorem visit_pair (f : Nat) :
    process f [true, false] = ([false, true], f) := by
  rfl

/-- Conversely, to emit a 1 after a 0, the first input must have been
    high. A blocked 0 would have left no spare two for the next bit. -/
theorem visit_pair_iff (f : Nat) (x y : Bool) :
    (process f [x, y]).1 = [false, true] ↔ x = true ∧ y = false := by
  cases x <;> cases y <;> cases f <;> simp [process, visit]

/-- Repeat the two-bit block x y exactly a times. -/
def blocks (x y : Bool) : Nat → List Bool
  | 0 => []
  | a+1 => x :: y :: blocks x y a

/-- Any number of 10 pairs can be peeled off at the front of the input.
    The tail is processed with the original supply. -/
theorem visit_blocks (f a : Nat) (xs : List Bool) :
    process f (blocks true false a ++ xs) =
      (blocks false true a ++ (process f xs).1, (process f xs).2) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [blocks, List.cons_append, process, visit, ih]

/-- Inserting any number of 10 pairs at any gap inserts the same number
    of 01 pairs there in the output. All other bits and the final supply
    agree with processing the two sides consecutively. -/
theorem insert_blocks (f a : Nat) (xs ys : List Bool) :
    process f (xs ++ (blocks true false a ++ ys)) =
      ((process f xs).1 ++ (blocks false true a ++ (process (process f xs).2 ys).1),
       (process f (xs ++ ys)).2) := by
  induction xs generalizing f with
  | nil => exact visit_blocks f a ys
  | cons x xs ih =>
    simp only [List.cons_append, process, ih]

/-- A capacity k+1 probe accepts the leading 1 unless initially full.
    In both cases the following 0 receives a unit. -/
theorem scan_pair (k c : Nat) (bound : c ≤ k+1) :
    scan (k+1) [true, false] c = (min c k, if c ≤ k then 1 else 0) := by
  by_cases h : c ≤ k
  · simp [scan, join, bit, h, show c < k+1 by omega, Nat.min_eq_left h]
  · have eq : c = k+1 := by omega
    subst c
    simp [scan, join, bit]

/-- Incoming load plus pickups equals outgoing load plus exactly one drop. -/
theorem scan_pair_drop (k c : Nat) (bound : c ≤ k+1) :
    c + (scan (k+1) [true, false] c).2 =
      (scan (k+1) [true, false] c).1 + 1 := by
  rw [scan_pair k c bound]
  simp only
  split <;> omega

/-- Simultaneously remove all occurrences of 10. A pair newly made
    adjacent by this operation survives until the next pass. Return the
    remaining word and the number of pairs removed. -/
def erasePairs : List Bool → List Bool × Nat
  | [] => ([], 0)
  | [true] => ([true], 0)
  | false :: xs =>
    let r := erasePairs xs
    (false :: r.1, r.2)
  | true :: false :: xs =>
    let r := erasePairs xs
    (r.1, r.2 + 1)
  | true :: true :: xs =>
    let r := erasePairs (true :: xs)
    (true :: r.1, r.2)

private theorem drop_false (xs : List Bool)
    (h : (false :: xs).getLast? ≠ some true) : xs.getLast? ≠ some true := by
  cases xs with
  | nil => simp
  | cons x xs => exact h

/-- At a boundary between processed blocks the smaller probe carries
    the larger probe's load capped at k. An extra unit coming in can
    occur only before a 1. Its pickup was counted in the preceding
    block, which explains the correction c-k on the left. -/
theorem scan_erase_aux (k : Nat) (w : List Bool) (c : Nat)
    (last : w.getLast? ≠ some true) (bound : c ≤ k+1)
    (entry : c ≤ k ∨ w.head? = some true) :
    (scan (k+1) w c).1 = (scan k (erasePairs w).1 (min c k)).1 ∧
    (scan (k+1) w c).2 + (c-k) = (erasePairs w).2 + (scan k (erasePairs w).1 (min c k)).2 := by
  induction w using erasePairs.induct generalizing c with
  | case1 =>
    simp at entry
    simp [erasePairs, scan, Nat.min_eq_left entry, Nat.sub_eq_zero_of_le entry]
  | case2 => simp at last
  | case3 xs ih =>
    simp at entry
    have h := ih (c-1) (drop_false xs last) (by omega) (.inl (by omega))
    rw [Nat.min_eq_left (show c-1 ≤ k by omega)] at h
    simpa [erasePairs, scan, join, bit, Nat.min_eq_left entry,
      Nat.sub_eq_zero_of_le entry, Nat.sub_eq_zero_of_le (show c-1 ≤ k by omega)] using h
  | case4 xs ih =>
    rw [List.getLast?_cons_cons] at last
    have h := ih (min c k) (drop_false xs last) (by omega) (.inl (by omega))
    rw [Nat.min_eq_left (show min c k ≤ k by omega)] at h
    rw [show true :: false :: xs = [true, false] ++ xs from rfl, scan_append]
    simp only [List.cons_append, List.nil_append, erasePairs, join, scan_pair k c bound]
    split <;> constructor <;> omega
  | case5 xs ih =>
    rw [List.getLast?_cons_cons] at last
    have h := ih (min (c+1) (k+1)) last (by omega) (.inr rfl)
    rw [erasePairs, scan, scan.eq_2 k]
    simp only [join, bit, ite_true]
    split <;> split <;> grind

/-- One pass of 10 elimination lowers the probe capacity by one and
    contributes one pickup per deleted pair. This includes k = 0. -/
theorem scan_erase (k : Nat) (w : List Bool) (last : w.getLast? ≠ some true) :
    (scan (k+1) w 0).2 = (erasePairs w).2 + (scan k (erasePairs w).1 0).2 := by
  simpa using (scan_erase_aux k w 0 last (by omega) (.inl (by omega))).2

/-- A trailing zero makes the result applicable to any original word.
    It can receive a unit but cannot increase the pickup count. -/
theorem scan_erase_append (k : Nat) (xs : List Bool) :
    let r := erasePairs (xs ++ [false])
    (scan (k+1) xs 0).2 = r.2 + (scan k r.1 0).2 := by
  have h := scan_erase k (xs ++ [false]) (by simp)
  rw [scan_append] at h
  simpa [join, scan, bit] using h

/-- A return that requires both components to reset has the least common
    multiple of their periods. The individual equivalences include time zero. -/
theorem joint_period (A B : Nat → Prop) (L D : Nat)
    (left : ∀ t, A t ↔ L ∣ t) (right : ∀ t, B t ↔ D ∣ t) (t : Nat) :
    A t ∧ B t ↔ Nat.lcm L D ∣ t := by
  rw [left, right]
  exact ⟨fun h => Nat.lcm_dvd h.1 h.2, fun h =>
    ⟨Nat.dvd_trans (Nat.dvd_lcm_left L D) h, Nat.dvd_trans (Nat.dvd_lcm_right L D) h⟩⟩

end PrimeGeometry.Elimination
