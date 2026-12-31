import Overlap

/-!
# Two finite calculations for the overlap question

A row stores a common denominator and then one numerator per rival.
Each block offers possible local ratios for one prime. The link from
the partition recurrence to these reduced tables is checked separately
by overlap_checks.py.
-/

namespace PrimeGeometry.Overlap

abbrev Block := List (List Nat)

/-- Multiply the components of one row from each block. -/
inductive Selection : List Block → List Nat → List Nat → Prop
  | done (xs) : Selection [] xs xs
  | step {bs b row xs ys} (mem : row ∈ b)
      (tail : Selection bs (List.zipWith (· * ·) xs row) ys) :
      Selection (b :: bs) xs ys

def test (a b : Nat) : List Nat → Bool
  | [] => false
  | d :: ns => ns.any (fun n => decide (b*n ≤ a*d ∧ n < d))

def check (a b : Nat) : List Block → List Nat → Bool
  | [], xs => test a b xs
  | group :: rest, xs =>
      group.all fun row => check a b rest (List.zipWith (· * ·) xs row)

theorem sound {a b : Nat} {blocks : List Block} {xs ys : List Nat}
    (chosen : Selection blocks xs ys) (ok : check a b blocks xs = true) :
    test a b ys = true := by
  induction chosen with
  | done => exact ok
  | step mem _ ih =>
    rw [check, List.all_eq_true] at ok
    exact ih (ok _ mem)

theorem bound {a b d : Nat} {ns : List Nat} (ok : test a b (d :: ns) = true) :
    ∃ n ∈ ns, b*n ≤ a*d ∧ n < d := by
  simpa [test] using ok

-- Target 19 against 0, 1, 9, 16, 24. Omit blocks of unit ratios.
def table26 : List Block := [
  [[8,4,1,4,64,8], [1,8,1,128,1,1], [1,8,32,2,4,1], [1,64,4,16,1,1]], -- 2
  [[729,27,9,1,1,243]], -- 3
  [[1,1,1,1,125,1], [1,1,1,5,5,1], [1,1,25,1,1,1], [1,25,5,1,5,5]], -- 5
  [[7,1,1,1,49,49], [1,1,1,49,1,1], [1,7,7,1,1,1], [1,49,1,1,1,1]], -- 7
  [[1,1,11,1,1,1]], -- 11
  [[1,1,1,1,1,19], [1,1,1,19,1,1]], -- 19
  [[1,1,1,1,31,1], [1,1,1,31,1,1], [1,1,31,1,1,1]], -- 31
  [[1,1,1,43,1,1]]] -- 43

-- Target 41 against 0, 1, 8, 20.
def table27 : List Block := [
  [[2,2,2,1,4], [1,1,1,256,1], [8,16,64,1,1], [16,64,64,1,16]], -- 2
  [[729,1,1,9,3]], -- 3
  [[1,1,1,1,25], [1,5,1,1,5], [1,25,1,1,1]], -- 5
  [[1,1,1,1,49], [1,1,1,49,7], [1,7,7,1,1]], -- 7
  [[1,1,1,11,1], [1,1,11,1,1], [1,11,1,1,1]], -- 11
  [[1,1,1,17,1]], -- 17
  [[1,1,19,1,1]], -- 19
  [[1,1,1,23,1], [1,1,23,1,1]], -- 23
  [[1,1,1,29,1]], -- 29
  [[1,1,1,1,31], [1,31,1,1,1]]] -- 31

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem bound26 {d : Nat} {ns : List Nat}
    (chosen : Selection table26 [1,1,1,1,1,1] (d :: ns)) :
    ∃ n ∈ ns, 81*n ≤ 77*d ∧ n < d :=
  bound (sound (a := 77) (b := 81) chosen (by decide +kernel))

theorem bound27 {d : Nat} {ns : List Nat}
    (chosen : Selection table27 [1,1,1,1,1] (d :: ns)) :
    ∃ n ∈ ns, 243*n ≤ 217*d ∧ n < d :=
  bound (sound (a := 217) (b := 243) chosen (by decide +kernel))

open PrimeGeometry.Layers.Visibility

/-- Each column of a selected product bounds some actual rival ratio
    from above. The denominators must be positive for a strict defeat. -/
def Covered {k : Nat} (table : List Block) (start : List Nat)
    (d : Fin k → Nat) (i : Fin k) : Prop :=
  ∃ D ns, 0 < D ∧ Selection table start (D :: ns) ∧
    ∀ n ∈ ns, ∃ j, D * d j ≤ n * d i

/-- The compressed tables can certify a hidden shift for any larger
    collection. Only one changing candidate and coverage on its cheaper
    side are needed. -/
theorem hidden_of_covered {k : Nat} (table : List Block) (start : List Nat)
    (defeat : ∀ D ns, Selection table start (D :: ns) → ∃ n ∈ ns, n < D)
    (d : Nat → Fin k → Nat) (w : Nat → Fin k) (wins : ∀ n, Wins (d n) (w n))
    (pos : ∀ n j, 0 < d n j) (t : Nat) (i : Fin k)
    (fixed : ∀ n j, j ≠ i → d (n+t) j = d n j)
    (left : ∀ n, d n i < d (n+t) i → Covered table start (d n) i)
    (right : ∀ n, d (n+t) i < d n i → Covered table start (d (n+t)) i) :
    ∀ n, label d w (n+t) = label d w n := by
  have loses (m : Nat) (h : Covered table start (d m) i) : ∃ j, d m j < d m i := by
    obtain ⟨D,ns,_,sel,cover⟩ := h
    obtain ⟨n,mem,lt⟩ := defeat D ns sel
    obtain ⟨j,hj⟩ := cover n mem
    exact ⟨j, Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hj
      (Nat.mul_lt_mul_of_pos_right lt (pos m i)))⟩
  exact blocked d w wins t i fixed (fun n lt => loses n (left n lt))
    (fun n lt => loses (n+t) (right n lt))

end PrimeGeometry.Overlap
