import Examples
import Stride

/-!
Three spare twos. The queue represents the bits in the order that will be
visited next. We prove the long cycle by following the visits between words
that have a single high bit. The cases n = 3 and n = 4 are included.
-/
namespace PrimeGeometry.Three
open PrimeGeometry.Examples

open PrimeGeometry.Stride

def visit : Word → Word
  | [] => []
  | true :: xs => xs ++ [false]
  | false :: xs => xs ++ [decide (xs.count true < 3)]

/-- The processed suffix stores the updated choices. -/
theorem scan (xs ys : Word) (f : Nat) (budget : f + (xs ++ ys).count true = 3) :
    run visit xs.length (xs ++ ys) = ys ++ sweep f xs := by
  induction xs generalizing f ys with
  | nil => simp [run, sweep]
  | cons t xs ih =>
    cases t
    · cases f with
      | zero =>
        have full : (xs ++ ys).count true = 3 := by simpa using budget
        simp only [List.length_cons, List.cons_append, run, visit, full, decide_false,
                   Nat.lt_irrefl 3, List.append_assoc, sweep]
        rw [ih (ys ++ [false]) 0]
        · simp
        · simpa using full
      | succ f =>
        have room : (xs ++ ys).count true < 3 := by
          simp only [List.cons_append, List.count_cons] at budget
          simp at budget ⊢
          omega
        simp only [List.length_cons, List.cons_append, run, visit, room,
                   decide_true, List.append_assoc, sweep]
        rw [ih (ys ++ [true]) f]
        · simp
        · simp at budget ⊢
          omega
    · simp only [List.length_cons, List.cons_append, run, visit, List.append_assoc, sweep]
      rw [ih (ys ++ [false]) (f + 1)]
      · simp
      · simp at budget ⊢
        omega

theorem turn_is_visits (w : Word) (bound : w.count true ≤ 3) :
    turn 3 w = run visit w.length w := by
  have h := scan w [] (3 - w.count true) (by rw [List.append_nil]; omega)
  simpa [turn] using h.symm

theorem after_is_visits (w : Word) (bound : w.count true ≤ 3) (k : Nat) :
    after 3 k w = run visit (w.length * k) w := by
  induction k generalizing w with
  | zero => simp [after, run]
  | succ k ih =>
    have length : (turn 3 w).length = w.length := sweep_length _ _
    have ok : (turn 3 w).count true ≤ 3 := by
      unfold turn
      have := sweep_bound (3 - w.count true) w
      omega
    rw [after, ih _ ok, length, Nat.mul_succ, Nat.add_comm, run_add, ← turn_is_visits _ bound]

/-- A path with a condition on the strictly intermediate words only. -/
structure Path (ok : Word → Prop) (t : Nat) (x y : Word) : Prop where
  ends : run visit t x = y
  inside : ∀ i, 0 < i → i < t → ok (run visit i x)

variable {x y z : Word} {s t : Nat} {ok : Word → Prop}

theorem Path.join (a : Path ok s x y) (b : Path ok t y z) (bridge : ok y) :
    Path ok (s+t) x z := by
  constructor
  · rw [run_add, a.ends, b.ends]
  · intro i hi ilt
    by_cases lt : i < s
    · exact a.inside i hi lt
    by_cases eq : i = s
    · rwa [eq, a.ends]
    rw [show i = s + (i-s) by omega, run_add, a.ends]
    exact b.inside _ (by omega) (by omega)

theorem Path.one (e : visit x = y) : Path ok 1 x y :=
  ⟨e, by intros; omega⟩

def low (n : Nat) : Word := List.replicate n false
def busy (w : Word) : Prop := 2 ≤ w.count true

@[simp] theorem count_low (n : Nat) : (low n).count true = 0 := by
  simp [low, List.count_replicate]

theorem low_cons (n : Nat) : low (n+1) = false :: low n := List.replicate_succ
theorem low_end (n : Nat) : low n ++ [false] = low (n+1) := List.replicate_succ'.symm

/-- At full height, any initial zeros slide to the back unchanged. -/
theorem blocked (a : Nat) (w : Word) (full : w.count true = 3) :
    Path busy a (low a ++ w) (w ++ low a) := by
  induction a generalizing w with
  | zero => exact ⟨by simp [low, run], by intros; omega⟩
  | succ a ih =>
    have first : Path busy 1 (low (a+1) ++ w) (low a ++ (w ++ [false])) :=
      Path.one (by rw [low_cons]; simp [visit, full])
    have tail := ih (w ++ [false]) (by simp [full])
    have whole := first.join tail (by simp [busy, full])
    rw [Nat.add_comm 1 a, List.append_assoc w] at whole
    exact whole

/-- One high bit, with `a` zeros before it and `b` after it. -/
def mark (a b : Nat) : Word := low a ++ true :: low b

@[simp] theorem mark_weight (a b : Nat) : (mark a b).count true = 1 := by
  simp [mark]

@[simp] theorem mark_length (a b : Nat) : (mark a b).length = a + (b + 1) := by
  simp [mark, low]

/-- With a high bit in the second place, the next two visits move it
    to the penultimate place. -/
theorem shortcut (q : Nat) :
    Path busy 2 (mark 1 (q+1)) (mark (q+1) 1) := by
  have first : Path busy 1 (mark 1 (q+1)) (true :: (low (q+1) ++ [true])) :=
    Path.one (by simp [mark, low_cons, visit, show low 0 = [] from rfl])
  have second : Path busy 1 (true :: (low (q+1) ++ [true])) (mark (q+1) 1) :=
    Path.one (by simp [mark, visit, low_cons, show low 0 = [] from rfl])
  exact first.join second (by simp [busy])

/-- At any later interior position, one full turn and two more visits
    leave the single high bit one place earlier. No singleton in between. -/
theorem long_leg (a b : Nat) :
    Path busy (a+b+6) (mark (a+2) (b+1)) (mark (a+1) (b+2)) := by
  have s1 : Path busy 1 (mark (a+2) (b+1))
      (false :: (low a ++ true :: (low (b+1) ++ [true]))) :=
    Path.one (by simp [mark, low_cons, visit])
  have s2 : Path busy 1 (false :: (low a ++ true :: (low (b+1) ++ [true])))
      (low a ++ true :: (low (b+1) ++ [true, true])) :=
    Path.one (by simp [visit])
  have s3 := blocked a (true :: (low (b+1) ++ [true, true])) (by simp)
  have s4 : Path busy 1 ((true :: (low (b+1) ++ [true, true])) ++ low a)
      (low (b+1) ++ true :: true :: low (a+1)) :=
    Path.one (by simp [visit, ← low_end])
  have s5 : Path busy 1 (low (b+1) ++ true :: true :: low (a+1))
      (low b ++ true :: true :: (low (a+1) ++ [true])) :=
    Path.one (by simp [low_cons, visit])
  have s6 := blocked b (true :: true :: (low (a+1) ++ [true])) (by simp)
  have s7 : Path busy 1 ((true :: true :: (low (a+1) ++ [true])) ++ low b)
      (true :: (low (a+1) ++ true :: low (b+1))) :=
    Path.one (by simp [visit, ← low_end])
  have s8 : Path busy 1 (true :: (low (a+1) ++ true :: low (b+1))) (mark (a+1) (b+2)) :=
    Path.one (by simp [visit, mark, low_end])
  have p2 := s1.join s2 (by simp [busy])
  have p3 := p2.join s3 (by simp [busy])
  have p4 := p3.join s4 (by simp [busy])
  have p5 := p4.join s5 (by simp [busy])
  have p6 := p5.join s6 (by simp [busy])
  have p7 := p6.join s7 (by simp [busy])
  have p := p7.join s8 (by simp [busy])
  rwa [show 1+1+a+1+1+b+1+1 = a+b+6 by omega] at p

/-- Avoid the singleton in position two, regardless of word length. -/
def away (w : Word) : Prop := ∀ j, w ≠ mark 1 j

theorem between (p : Path busy t x y) : Path away t x y := by
  refine ⟨p.ends, ?_⟩
  intro i hi hi' j e
  have h := p.inside i hi hi'
  unfold busy at h
  rw [e, mark_weight] at h
  omega

theorem later (a b : Nat) : away (mark (a+2) b) := by
  intro j
  simp [mark, low_cons, show low 0 = [] by rfl]

/-- Starting at position `a+2`, reach E₂ after exactly `a` long segments. -/
theorem descent (a b : Nat) :
    Path away (a * (a+b+5)) (mark (a+1) (b+1)) (mark 1 (b+a+1)) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨rfl, by intros; omega⟩
  | succ a ih =>
    have head := between (long_leg a b)
    cases a with
    | zero =>
      rw [Nat.one_mul, show 1+b+5 = 0+b+6 by omega]
      simpa using head
    | succ a =>
      have rest := ih (b+1)
      have p := head.join rest (later a (b+2))
      rw [show b+1+(a+1)+1 = b+(a+2)+1 by omega,
          show a+1+(b+1)+5 = a+1+b+6 by omega, Nat.add_comm (a+1+b+6),
          ← Nat.succ_mul] at p
      simpa only [show a+2+b+5 = a+1+b+6 by omega] using p

/-- Write n = q+3, including the smallest case q = 0. -/
def period (q : Nat) := 2 + q * (q+5)

theorem visit_cycle (q : Nat) :
    Path away (period q) (mark 1 (q+1)) (mark 1 (q+1)) := by
  cases q with
  | zero => exact between (shortcut 0)
  | succ q =>
    have p := (between (shortcut (q+1))).join (descent (q+1) 0) (later q 1)
    simpa [period] using p

theorem period_eq (q : Nat) : period q + 4 = (q+3)*(q+2) := by
  simp only [period, Nat.add_mul, Nat.mul_add, Nat.mul_comm 3 q]
  omega

theorem gcd_four (q : Nat) : Nat.gcd (q+3) (period q) = Nat.gcd (q+3) 4 := by
  have mult : q+3 ∣ period q + 4 := period_eq q ▸ Nat.dvd_mul_right (q+3) (q+2)
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have h := Nat.dvd_sub (Nat.dvd_trans (Nat.gcd_dvd_left _ (period q)) mult)
      (Nat.gcd_dvd_right (q+3) (period q))
    simpa using h
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have h := Nat.dvd_sub (Nat.dvd_trans (Nat.gcd_dvd_left _ 4) mult)
      (Nat.gcd_dvd_right (q+3) 4)
    simpa using h

/-- With n = q+3 pairs and budget 3, the word whose only upper choice
    is position two first returns in (n(n−1)−4)/gcd(n,4) full turns. -/
theorem singleton_period (q : Nat) :
    let n := q+3
    let k := (n*(n-1)-4) / Nat.gcd n 4
    let w := mark 1 (q+1)
    w ∈ starts n 3 ∧ 0 < k ∧ after 3 k w = w ∧
      ∀ i, 0 < i → i < k → after 3 i w ≠ w := by
  dsimp only
  have p := visit_cycle q
  have pos : 0 < period q := by unfold period; omega
  have cert := exact_stride visit (mark 1 (q+1)) (period q) (q+3)
    pos p.ends (fun i hi hl => p.inside i hi hl (q+1)) (by omega)
  have len : (mark 1 (q+1)).length = q+3 := by rw [mark_length]; omega
  have bound : (mark 1 (q+1)).count true ≤ 3 := by simp
  refine ⟨(mem_starts _ _ _).mpr ⟨len, bound⟩, ?_⟩
  have eq : (q+3)*(q+3-1)-4 = period q := by
    rw [show q+3-1 = q+2 by omega, ← period_eq, Nat.add_sub_cancel]
  simp only [eq, after_is_visits _ bound, len, ← gcd_four]
  exact cert

end PrimeGeometry.Three
