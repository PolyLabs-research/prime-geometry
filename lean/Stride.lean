import Std

/-!
# From a period in visits to a period in turns

A turn samples every n-th visit. If x first returns after P visits,
its first return seen at a turn boundary occurs at lcm(n, P) visits.
No assumption about the other states of the system is needed.
-/

namespace PrimeGeometry.Stride

variable {α : Type}

def run (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => run f k (f x)

theorem run_add (f : α → α) (s t : Nat) (x : α) :
    run f (s + t) x = run f t (run f s x) := by
  induction s generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ s ih =>
    rw [Nat.succ_add]
    exact ih (f x)

theorem repeats (f : α → α) (x : α) (P : Nat) (closed : run f P x = x) (q : Nat) :
    run f (P * q) x = x := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, run_add, ih, closed]

/-- Removing any number of complete periods leaves the same state.
    A return with positive remainder would contradict minimality. -/
theorem return_iff (f : α → α) (x : α) (P : Nat)
    (hp : 0 < P) (closed : run f P x = x)
    (least : ∀ i, 0 < i → i < P → run f i x ≠ x) (k : Nat) :
    run f k x = x ↔ P ∣ k := by
  constructor
  · intro h
    have rest : run f (P * (k / P) + k % P) x = x := by
      rw [Nat.div_add_mod]
      exact h
    rw [run_add, repeats f x P closed] at rest
    exact Nat.dvd_iff_mod_eq_zero.mpr
      (Nat.eq_zero_of_not_pos fun pos => least (k % P) pos (Nat.mod_lt k hp) rest)
  · rintro ⟨q, rfl⟩
    exact repeats f x P closed q

/-- A stride of n visits has least period P divided by gcd(n,P).
    The return after k strides is expressed directly as n*k visits. -/
theorem exact_stride (f : α → α) (x : α) (P n : Nat)
    (hp : 0 < P) (closed : run f P x = x)
    (least : ∀ i, 0 < i → i < P → run f i x ≠ x) (hn : 0 < n) :
    0 < P / Nat.gcd n P ∧
    run f (n * (P / Nat.gcd n P)) x = x ∧
    ∀ i, 0 < i → i < P / Nat.gcd n P → run f (n * i) x ≠ x := by
  have stride : n * (P / Nat.gcd n P) = Nat.lcm n P := by
    rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc n (Nat.gcd_dvd_right n P)]
  refine ⟨Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_right n P))
    (Nat.gcd_pos_of_pos_right n hp), ?_, ?_⟩
  · rw [stride]
    exact (return_iff f x P hp closed least _).mpr (Nat.dvd_lcm_right n P)
  · intro i hi short h
    have multiple : Nat.lcm n P ∣ n * i :=
      Nat.lcm_dvd ⟨i, rfl⟩ ((return_iff f x P hp closed least _).mp h)
    have earlier := Nat.mul_lt_mul_of_pos_left short hn
    rw [stride] at earlier
    exact Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.mul_pos hn hi) multiple) earlier

end PrimeGeometry.Stride
