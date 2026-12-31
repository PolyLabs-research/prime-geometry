import QueueWalk
import Patterns

/-!
# One step of the expanded walk

Cut the long queue *at a surviving bit*. Its encoding extends through
the last gap. If the shorter visit emits 0 we drop a terminal 0. If it
emits 1 we add a terminal 1. This one-bit adjustment lets the proof
use finite queues even at cuts far from a block.
-/

namespace PrimeGeometry.Layers
open PrimeGeometry.Elimination PrimeGeometry.Probe PrimeGeometry.Patterns

abbrev Phase := Q × List Nat

def advance (p : Phase) : Phase := (step p.1, rot p.2)

def inserts (p : Phase) := p.2.headD 0 + edge p.1

def expand (p : Phase) : Q :=
  let z := emit p.1
  let w := weave z p.1.1 p.2
  (if z then w ++ [true] else w.dropLast, p.1.2)

structure Fits (p : Phase) : Prop where
  pos : 0 < p.1.1.length
  len : p.1.1.length = p.2.length
  layer : 0 < p.2.sum + height p.1

theorem Fits.next {p : Phase} (hp : Fits p) : Fits (advance p) := by
  simp only [advance]
  constructor <;> simp only [step_length hp.pos, rot_length, rot_sum, step_height _ hp.pos]
  · exact hp.pos
  · exact hp.len
  · exact hp.layer

theorem weave_size (xs : List Bool) (ms : List Nat) (z : Bool) (h : xs.length = ms.length) :
    (weave z xs ms).length = xs.length + 2 * (ms.sum + peaks z xs) ∧
    (weave z xs ms).count true = xs.count true + ms.sum + peaks z xs := by
  have aux (a : Nat) : (blocks true false a).length = 2*a ∧
      (blocks true false a).count true = a := by
    induction a <;> simp [blocks, *] <;> omega
  induction xs generalizing ms with
  | nil => cases ms <;> simp_all [weave, peaks]
  | cons x xs ih =>
    cases ms with
    | nil => simp at h
    | cons m ms =>
      obtain ⟨l,c⟩ := ih ms (by simpa using h)
      simp only [weave, peaks, List.length_cons, List.sum_cons, List.length_append,
        List.count_cons, List.count_append, l, c, (aux _).1, (aux _).2]
      omega

private theorem ends_zero (xs : List Bool) (ms : List Nat)
    (h : xs.length = ms.length) (pos : 0 < xs.length) :
    ∃ w, weave false xs ms = w ++ [false] := by
  have pair (a : Nat) : ∃ w, blocks true false (a+1) = w ++ [false] := by
    induction a with
    | zero => exact ⟨[true],rfl⟩
    | succ a ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨true :: false :: w, by rw [blocks,hw]; rfl⟩
  induction xs generalizing ms with
  | nil => contradiction
  | cons x xs ih =>
    cases ms with
    | nil => simp at h
    | cons m ms =>
      have l : xs.length = ms.length := by simpa using h
      by_cases he : xs = []
      · subst xs
        have hm : ms = [] := by simpa using l.symm
        subst ms
        cases x with
        | false =>
          cases m with
          | zero => exact ⟨[], rfl⟩
          | succ m =>
            obtain ⟨w,hw⟩ := pair m
            exact ⟨false :: w, by simp [weave, peak, hw]⟩
        | true =>
          obtain ⟨w,hw⟩ := pair m
          exact ⟨true :: w, by simp [weave, peak, hw]⟩
      · obtain ⟨w,hw⟩ := ih ms l (List.length_pos_iff.mpr he)
        refine ⟨x :: (blocks true false (m + peak x (xs.headD false)) ++ w), ?_⟩
        rw [weave, hw, List.cons_append, List.append_assoc]

private def pad (z : Bool) : List Bool := if z then [true,true] else []

private theorem cut (p : Phase) (hp : 0 < p.1.1.length) (hl : p.1.1.length = p.2.length) :
    (expand p).1 ++ [emit p.1] = weave (emit p.1) p.1.1 p.2 ++ pad (emit p.1) := by
  simp only [expand]
  cases emit p.1 with
  | false =>
    obtain ⟨w,hw⟩ := ends_zero _ _ hl hp
    simp [pad, hw]
  | true => simp [pad]

theorem expanded_size (p : Phase) (hp : 0 < p.1.1.length) (hl : p.1.1.length = p.2.length) :
    (expand p).1.length + 1 = p.1.1.length + 2 * (p.2.sum + height p.1) ∧
    budget (expand p) = budget p.1 + (p.2.sum + height p.1) := by
  have l := congrArg List.length (cut p hp hl)
  have c := congrArg (List.count true) (cut p hp hl)
  obtain ⟨wl,wc⟩ := weave_size p.1.1 p.2 (emit p.1) hl
  simp only [List.length_append, List.count_append, wl, wc] at l c
  unfold budget height
  rw [show (expand p).2 = p.1.2 from rfl]
  clear wl wc
  cases he : emit p.1 <;> simp [he, pad] at l c ⊢ <;> omega

theorem Fits.long {p : Phase} (hp : Fits p) : 0 < (expand p).1.length := by
  have := (expanded_size p hp.pos hp.len).1
  have := hp.layer
  omega

theorem expanded_front (p : Phase) (hp : Fits p) : front (expand p) = front p.1 := by
  have h := congrArg List.head? (cut p hp.pos hp.len)
  have a := hp.pos
  have b := hp.len
  have c := hp.long
  unfold front
  cases e : (expand p).1 <;> cases u : p.1.1 <;> cases v : p.2 <;>
    simp_all [weave]

theorem expanded_block (p : Phase) (hp : Fits p) : Block (expand p) ↔ Block p.1 := by
  unfold Block
  rw [expanded_front p hp]
  rfl

theorem blocked_cut (p : Phase) (hp : 0 < p.1.1.length) (hl : p.1.1.length = p.2.length)
    (hb : Block p.1) : (expand p).1 ++ [false] = weave false p.1.1 p.2 := by
  have e : emit p.1 = false := by rw [emit, hb.1, hb.2]; rfl
  simpa [e,pad] using cut p hp hl

/-- Moving a gap from the front to the back changes its mandatory
    insertion exactly when the boundary bit changes. -/
private theorem gap (m : Nat) (z t : Bool) :
    pad z ++ blocks false true (m + peak t z) ++ [t] =
      z :: (blocks true false (m + peak z t) ++ pad t) := by
  have shift (a : Nat) :
      blocks false true a ++ [false] = false :: blocks true false a := by
    induction a with
    | zero => rfl
    | succ a ih => rw [blocks, List.cons_append, List.cons_append, ih]; rfl
  have shift' (a : Nat) :
      true :: (blocks false true a ++ [true]) = blocks true false a ++ [true,true] := by
    induction a with
    | zero => rfl
    | succ a ih =>
      change true :: false :: (true :: (blocks false true a ++ [true])) = _
      rw [ih]; rfl
  cases z <;> cases t
  · simpa [pad,peak] using shift m
  · change blocks false true (m+1) ++ [true] = _
    rw [blocks, List.cons_append, List.cons_append, shift']; rfl
  · change true :: true :: (blocks false true m ++ [false]) = _
    rw [shift]; simp [pad, peak, blocks]
  · exact congrArg (true :: ·) (shift' m)

theorem weave_end (xs : List Bool) (ms : List Nat) (z t : Bool) (m : Nat)
    (h : xs.length = ms.length) :
    weave t (xs ++ [z]) (ms ++ [m]) =
    weave z xs ms ++ (z :: blocks true false (m + peak z t)) := by
  induction xs generalizing ms with
  | nil => cases ms <;> simp_all [weave]
  | cons x xs ih =>
    cases ms with
    | nil => simp at h
    | cons a ms =>
      have he : (xs ++ [z]).headD t = xs.headD z := by cases xs <;> rfl
      simp only [List.cons_append, weave, he, ih ms (by simpa using h), List.append_assoc]

/-- The old queue followed by the emissions equals the visited group
    followed by the next queue. This is valid even for overlapping windows. -/
theorem splice (p : Phase) (hp : Fits p) :
    (expand p).1 ++ (emit p.1 :: blocks false true (inserts p)) =
      front p.1 :: (blocks true false (inserts p) ++ (expand (advance p)).1) := by
  let z := emit p.1
  let t := emit (advance p).1
  let m := p.2.headD 0
  have left : weave z p.1.1 p.2 = front p.1 ::
      (blocks true false (inserts p) ++ weave z p.1.1.tail p.2.tail) := by
    have pos := hp.pos
    have len := hp.len
    obtain ⟨⟨_|⟨x,xs⟩,f⟩,_|⟨a,ms⟩⟩ := p <;> simp at pos len
    simp only [weave, inserts, edge, front_next]
    rfl
  have right : weave t (advance p).1.1 (advance p).2 =
      weave z p.1.1.tail p.2.tail ++ (z :: blocks true false (m + peak z t)) := by
    have r : rot p.2 = p.2.tail ++ [m] := by
      have : 0 < p.2.length := hp.len ▸ hp.pos
      unfold m
      cases h : p.2 <;> simp_all [rot]
    change weave t (p.1.1.tail ++ [z]) (rot p.2) = _
    rw [r, weave_end _ _ _ _ _ (by simp [hp.len])]
  apply List.append_cancel_right (bs := [t])
  rw [show emit p.1 :: blocks false true (inserts p) = [z] ++ blocks false true (inserts p) by rfl, ← List.append_assoc]
  rw [cut p hp.pos hp.len, left]
  conv =>
    rhs
    rw [List.cons_append, List.append_assoc, cut _ hp.next.pos hp.next.len, right]
  simp only [List.append_assoc, List.cons_append]
  rw [show inserts p = m + peak t z from congrArg (m + ·) (transition p.1)]
  simpa [List.append_assoc] using congrArg
    (fun w => front p.1 :: (blocks true false (m + peak t z) ++ (weave z p.1.1.tail p.2.tail ++ w)))
    (gap m z t)

end PrimeGeometry.Layers
