import Encoding
import Examples
import Stride

/-!
# A queue with its free supply

The supply is stored explicitly. At fixed budget it is determined by the
word. One step rotates a single emission to the back of the queue.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Probe PrimeGeometry.Stride PrimeGeometry.Examples

abbrev Q := List Bool × Nat

def front (q : Q) := q.1.headD false
def emit (q : Q) := (visit q.2 (front q)).1
def step (q : Q) : Q := (q.1.tail ++ [emit q], (visit q.2 (front q)).2)
def budget (q : Q) := q.1.count true + q.2
def Block (q : Q) := front q = false ∧ q.2 = 0
def edge (q : Q) := peak (front q) (front (step q))
def height (q : Q) := peaks (emit q) q.1 + (emit q).toNat

@[simp] theorem step_cons (x : Bool) (xs : List Bool) (f : Nat) :
    step (x :: xs, f) = (xs ++ [(visit f x).1], (visit f x).2) := rfl

theorem step_length {q : Q} (hq : 0 < q.1.length) :
    (step q).1.length = q.1.length := by
  simp [step]; omega

theorem step_budget {q : Q} (hq : 0 < q.1.length) :
    budget (step q) = budget q := by
  obtain ⟨_|⟨x,xs⟩,f⟩ := q
  · simp at hq
  cases x <;> cases f <;> simp [budget, visit] <;> omega

theorem front_next (x : Bool) (xs : List Bool) (f : Nat) :
    front (step (x :: xs, f)) = xs.headD (visit f x).1 := by
  cases xs <;> rfl

/-- Descents of the input correspond exactly to ascents of the output. -/
theorem transition (q : Q) : edge q = peak (emit (step q)) (emit q) := by
  unfold edge emit
  change peak (front q) (front (step q)) = peak (visit (visit q.2 (front q)).2 (front (step q))).1 (visit q.2 (front q)).1
  generalize front (step q) = y
  generalize front q = x
  cases x <;> cases y <;> cases q.2 <;> simp [visit, peak]

theorem peaks_end (xs : List Bool) (z w : Bool) :
    peaks w (xs ++ [z]) = peaks z xs + peak z w := by
  induction xs with
  | nil => simp [peaks]
  | cons x xs ih =>
    rw [List.cons_append, peaks, peaks, ih, Nat.add_assoc]
    cases xs <;> rfl

/-- The correction by the emitted bit keeps the layer height constant
    even at cuts where the visit succeeds. -/
theorem step_height (q : Q) (hq : 0 < q.1.length) :
    height (step q) = height q := by
  obtain ⟨_|⟨x,xs⟩,f⟩ := q
  · simp at hq
  let q : Q := (x :: xs, f)
  have e := transition q
  unfold edge at e
  rw [show front (step q) = xs.headD (emit q) from front_next x xs f] at e
  change peaks (emit (step q)) (xs ++ [emit q]) + (emit (step q)).toNat =
    peaks (emit q) (front q :: xs) + (emit q).toNat
  rw [peaks_end, peaks, e]
  cases emit q <;> cases emit (step q) <;> simp [peak] <;> omega

/-- Process a known prefix of an input stream, even if it spans more
    than one queue length. -/
theorem read_step (w : List Bool) (f : Nat) (x : Bool) (xs ys : List Bool)
    (hw : 0 < w.length) (h : w ++ ((visit f x).1 :: ys) = x :: xs) :
    front (w,f) = x ∧ (step (w,f)).1 ++ ys = xs ∧ (step (w,f)).2 = (visit f x).2 := by
  cases w with
  | nil => contradiction
  | cons y w =>
    simp only [List.cons_append, List.cons.injEq] at h
    rw [h.1]
    exact ⟨rfl, by simpa using h.2, rfl⟩

theorem sweep_step (xs ys : List Bool) (f : Nat) :
    (run step xs.length (xs ++ ys, f)).1 = ys ++ sweep f xs := by
  induction xs generalizing ys f with
  | nil => simp [run, sweep]
  | cons x xs ih =>
    rw [List.length_cons, run, List.cons_append, step_cons, List.append_assoc, ih]
    cases x <;> cases f <;> simp [sweep, visit]

theorem run_props (q : Q) (hq : 0 < q.1.length) (k : Nat) :
    (run step k q).1.length = q.1.length ∧ budget (run step k q) = budget q ∧
    height (run step k q) = height q := by
  induction k generalizing q with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    rw [run]
    obtain ⟨a,b,c⟩ := ih (step q) (by rwa [step_length hq])
    exact ⟨a.trans (step_length hq), b.trans (step_budget hq), c.trans (step_height q hq)⟩

theorem after_eq (q : Q) (hq : 0 < q.1.length) (k : Nat) :
    after (budget q) k q.1 = (run step (q.1.length * k) q).1 := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    let r := run step q.1.length q
    have hr : r.1 = turn (budget q) q.1 := by
      simpa [turn, budget] using sweep_step q.1 [] q.2
    obtain ⟨len,b,_⟩ := run_props q hq q.1.length
    rw [after, ← hr, Nat.mul_succ, Nat.add_comm, run_add]
    have a := ih r (by change 0 < (run step q.1.length q).1.length; omega)
    change r.1.length = _ at len
    change budget r = _ at b
    rwa [b, len] at a

theorem after_return (q : Q) (hq : 0 < q.1.length) (k : Nat) :
    after (budget q) k q.1 = q.1 ↔ run step (q.1.length * k) q = q := by
  rw [after_eq q hq]
  refine ⟨fun h => Prod.ext h ?_, fun h => congrArg Prod.fst h⟩
  have a := (run_props q hq (q.1.length * k)).2.1
  unfold budget at a
  rw [h] at a
  omega

end PrimeGeometry.Layers
