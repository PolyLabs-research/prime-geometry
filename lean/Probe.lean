import Std

/-!
# A capacity-k probe through an exchange

Each reading returns (new load, number picked up). The swap is local:
reading a supply of twos followed by one choice has exactly the same
effect as reading the changed choice followed by the changed supply.
For a closed traversal we may also move the cut. This changes the
starting load and preserves the pickup total.
-/

namespace PrimeGeometry.Probe

abbrev Reading := Nat → Nat × Nat

/-- Supply f receives the whole incoming load. Only the twos already
    there can be picked up, using the space available before unloading. -/
def reservoir (k f : Nat) : Reading := fun c =>
  let t := min (k - c) f
  (t, t)

/-- An occupied place gives one if there is room. An empty place
    receives one if the probe has any. Subtraction on Nat stops at zero. -/
def bit (k : Nat) (x : Bool) : Reading := fun c =>
  if x then
    if c < k then (c + 1, 1) else (c, 0)
  else (c - 1, 0)

/-- Read a, then b, adding both pickup counts. -/
def join (a b : Reading) : Reading := fun c =>
  let (d, p) := a c
  let (e, q) := b d
  (e, p + q)

/-- The changed bit and remaining free twos after a single visit. -/
def visit : Nat → Bool → Bool × Nat
  | f, true => (false, f + 1)
  | 0, false => (false, 0)
  | f + 1, false => (true, f)

/-- The two readings agree on both components, even for k = 0. -/
theorem swap (k f : Nat) (x : Bool) (c : Nat) (hc : c ≤ k) :
    join (reservoir k f) (bit k x) c =
    join (bit k (visit f x).1) (reservoir k (visit f x).2) c := by
  cases x <;> cases f <;>
    simp [join, bit, reservoir, visit] <;>
    grind

def scan (k : Nat) : List Bool → Reading
  | [] => fun c => (c, 0)
  | x :: xs => join (bit k x) (scan k xs)

/-- Place the cut just before the reservoir. -/
def circuit (k f : Nat) (w : List Bool) : Reading :=
  join (reservoir k f) (scan k w)

def Closed (k f : Nat) (w : List Bool) (c p : Nat) : Prop :=
  c ≤ k ∧ circuit k f w c = (c, p)

theorem join_assoc (a b d : Reading) :
    join (join a b) d = join a (join b d) := by
  funext c
  simp [join, Nat.add_assoc]

theorem scan_append (k : Nat) (xs ys : List Bool) :
    scan k (xs ++ ys) = join (scan k xs) (scan k ys) := by
  induction xs with
  | nil => funext c; simp [scan, join]
  | cons x xs ih => rw [List.cons_append, scan, ih, scan, join_assoc]

theorem bit_bound (k : Nat) (x : Bool) (c : Nat) (hc : c ≤ k) : (bit k x c).1 ≤ k := by
  cases x <;> simp [bit] <;> grind

theorem scan_bound (k : Nat) (w : List Bool) (c : Nat) (hc : c ≤ k) :
    (scan k w c).1 ≤ k := by
  induction w generalizing c with
  | nil => exact hc
  | cons x xs ih => exact ih _ (bit_bound k x c hc)

theorem circuit_bound (k f : Nat) (w : List Bool) (c : Nat) :
    (circuit k f w c).1 ≤ k :=
  scan_bound k w (min (k - c) f) (by omega)

/-- Cut a closed traversal just after a, preserving its pickup total. -/
theorem rotate (a b : Reading) (c p : Nat) (h : join a b c = (c, p)) :
    join b a (a c).1 = ((a c).1, p) := by
  simp [join] at h ⊢
  rw [h.1, Nat.add_comm]
  exact ⟨rfl, h.2⟩

/-- The changed bit may be read first, with no change to the recorded result. -/
theorem visit_front (k f : Nat) (x : Bool) (xs : List Bool) (c : Nat) (hc : c ≤ k) :
    circuit k f (x :: xs) c =
    join (bit k (visit f x).1) (circuit k (visit f x).2 xs) c := by
  unfold circuit
  rw [scan, ← join_assoc, ← join_assoc]
  exact congrArg (fun z : Nat × Nat => ((scan k xs z.1).1, z.2 + (scan k xs z.1).2))
    (swap k f x c hc)

/-- Appending the changed bit to the queue reads it after the other places. -/
theorem visit_back (k g : Nat) (xs : List Bool) (y : Bool) :
    circuit k g (xs ++ [y]) = join (circuit k g xs) (bit k y) := by
  have one : scan k [y] = bit k y := by
    funext c
    simp [scan, join]
  unfold circuit
  rw [scan_append, one, join_assoc]

/-- A visit takes (f, x :: xs) to (g, xs ++ [y]). Move the cut just
    past y to obtain an explicit closed load for the new word. -/
theorem closed_visit (k f : Nat) (x : Bool) (xs : List Bool) (c p : Nat)
    (h : Closed k f (x :: xs) c p) :
    Closed k (visit f x).2 (xs ++ [(visit f x).1]) (bit k (visit f x).1 c).1 p := by
  obtain ⟨hc, eq⟩ := h
  rw [visit_front k f x xs c hc] at eq
  refine ⟨bit_bound _ _ _ hc, ?_⟩
  rw [visit_back]
  exact rotate _ _ _ _ eq

/-- For each fixed capacity, the set of possible closed pickup totals
    is unchanged in both directions. Existence and uniqueness of a
    closed load are not required. -/
theorem closed_iff (k f : Nat) (x : Bool) (xs : List Bool) (p : Nat) :
    (∃ c, Closed k f (x :: xs) c p) ↔
    (∃ d, Closed k (visit f x).2 (xs ++ [(visit f x).1]) d p) := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨_, closed_visit k f x xs c p h⟩
  · rintro ⟨d, _, eq⟩
    rw [visit_back] at eq
    have hc := circuit_bound k (visit f x).2 xs d
    refine ⟨_, hc, ?_⟩
    rw [visit_front _ _ _ _ _ hc]
    exact rotate _ _ _ _ eq

/-- If zeros outnumber ones by at least the incoming load, the final
    load agrees with a scan from empty. The pickup counts can differ. -/
theorem forget (k : Nat) (w : List Bool) (c : Nat)
    (long : c + 2 * w.count true ≤ w.length) :
    (scan k w c).1 = (scan k w 0).1 := by
  induction w generalizing c with
  | nil => simp at long; subst c; rfl
  | cons x xs ih =>
    cases x
    · cases c with
      | zero => rfl
      | succ c =>
        simp at long
        exact ih c (by omega)
    · simp at long
      change (scan k xs (bit k true c).1).1 = (scan k xs (bit k true 0).1).1
      have bound (v : Nat) : (bit k true v).1 ≤ v + 1 := by simp [bit]; split <;> omega
      exact (ih _ (by have := bound c; omega)).trans (ih _ (by have := bound 0; omega)).symm

/-- Starting load of a closed circuit. Read the bits once from empty. -/
def initial (k : Nat) (w : List Bool) := (scan k w 0).1

/-- The common pickup total, computed without finding the orbit minimum. -/
def energy (k f : Nat) (w : List Bool) := (circuit k f w (initial k w)).2

/-- The return load is constant on the range n ≥ 2b−1, b = f + weight. -/
theorem return_load (k f : Nat) (w : List Bool) (c : Nat)
    (room : 2 * (f + w.count true) ≤ w.length + 1) :
    (circuit k f w c).1 = initial k w := by
  change (scan k w (min (k-c) f)).1 = (scan k w 0).1
  by_cases z : f = 0
  · simp [z]
  · exact forget _ _ _ (by omega)

theorem closed_energy (k f : Nat) (w : List Bool)
    (room : 2 * (f + w.count true) ≤ w.length + 1) :
    Closed k f w (initial k w) (energy k f w) := by
  refine ⟨scan_bound _ _ _ (by omega), ?_⟩
  exact Prod.ext (return_load _ _ _ _ room) rfl

/-- There is exactly one closed reading in the indicated range. -/
theorem unique_closed (k f : Nat) (w : List Bool) (c p : Nat)
    (room : 2 * (f + w.count true) ≤ w.length + 1)
    (h : Closed k f w c p) :
    c = initial k w ∧ p = energy k f w := by
  have eq := return_load k f w c room
  rw [h.2] at eq
  change c = initial k w at eq
  refine ⟨eq, ?_⟩
  rw [energy, ← eq, h.2]

/-- Unconditional preservation of the computed total on every legal
    state with n ≥ 2b−1, for every probe capacity k. -/
theorem energy_visit (k f : Nat) (x : Bool) (xs : List Bool)
    (room : 2 * (f + (x :: xs).count true) ≤ (x :: xs).length + 1) :
    energy k f (x :: xs) =
      energy k (visit f x).2 (xs ++ [(visit f x).1]) := by
  have h := closed_visit k f x xs _ _ (closed_energy k f (x :: xs) room)
  exact (unique_closed _ _ _ _ _ (by
    cases x <;> cases f <;> simp [visit] at room ⊢ <;> omega) h).2

end PrimeGeometry.Probe
