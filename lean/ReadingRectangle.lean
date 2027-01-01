import Std

/-!
# Multiplicity of a bounded sum

For a prescribed number of integer entries, their sum and their common
interval, decide whether there are zero, one or several multisets.
Permuting the entries does not change the multiset.
-/

namespace PrimeGeometry.Squares.ReadingRectangle

/-- A list representing n integers from the closed interval [lo, hi]. -/
def Realises (n lo hi s : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ xs.sum = s ∧ ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi

/-- There is exactly one multiset, allowing arbitrary list order. -/
def Unique (n lo hi s : Nat) : Prop :=
  ∃ xs, Realises n lo hi s xs ∧ ∀ ys, Realises n lo hi s ys → ys.Perm xs

/-- The four quantities controlling uniqueness once the sum is feasible. -/
def margin (n lo hi s : Nat) :=
  min (min n (hi-lo)) (min (s-n*lo) (n*hi-s))

variable {n lo hi s : Nat} {xs ys : List Nat}

private theorem sum_bounds (b : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) :
    xs.length*lo ≤ xs.sum ∧ xs.sum ≤ xs.length*hi := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at b
    have := ih b.2
    rw [List.sum_cons, List.length_cons, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
    omega

theorem bounds (p : Realises n lo hi s xs) : n*lo ≤ s ∧ s ≤ n*hi := by
  simpa only [p.1, p.2.1] using sum_bounds p.2.2

/-- Split a feasible sum between two closed intervals of integers. -/
private theorem distribute {a b c d : Nat} (ab : a ≤ b) (cd : c ≤ d)
    (low : a+c ≤ s) (high : s ≤ b+d) :
    ∃ x y : Nat, a ≤ x ∧ x ≤ b ∧ c ≤ y ∧ y ≤ d ∧ x+y = s := by
  exact ⟨max a (s-d), s-max a (s-d), by omega⟩

/-- Every integer sum between the two extremes occurs. -/
theorem exists_iff :
    (∃ xs, Realises n lo hi s xs) ↔ n*lo ≤ s ∧ s ≤ n*hi := by
  constructor
  · rintro ⟨xs, p⟩
    exact bounds p
  · rintro ⟨low, high⟩
    induction n generalizing s with
    | zero =>
      simp only [Nat.zero_mul] at high
      exact ⟨[], rfl, by simpa using (Nat.eq_zero_of_le_zero high).symm, by simp⟩
    | succ n ih =>
      have le : lo ≤ hi :=
        Nat.le_of_mul_le_mul_left (Nat.le_trans low high) (by omega)
      rw [Nat.succ_mul] at low high
      obtain ⟨t, x, lt, ht, lx, hx, eq⟩ :=
        distribute (Nat.mul_le_mul_left n le) le low high
      obtain ⟨xs, len, sum, b⟩ := ih lt ht
      exact ⟨x::xs, by simp [len], by simp [sum]; omega,
        List.forall_mem_cons.mpr ⟨⟨lx, hx⟩, b⟩⟩

/-- In two consecutive values, the sum fixes both counts. -/
private theorem adjacent_counts {a : Nat} (b : ∀ x ∈ xs, a ≤ x ∧ x ≤ a+1) :
    xs.count a + xs.count (a+1) = xs.length ∧
    xs.length*a + xs.count (a+1) = xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at b
    have := ih b.2
    rcases show x = a ∨ x = a+1 by omega with rfl | eq
    · simp [Nat.succ_mul]
      omega
    · subst x
      simp [Nat.succ_mul]
      omega

private theorem adjacent {a : Nat}
    (bx : ∀ x ∈ xs, a ≤ x ∧ x ≤ a+1) (by' : ∀ x ∈ ys, a ≤ x ∧ x ≤ a+1)
    (len : xs.length = ys.length) (sum : xs.sum = ys.sum) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro z
  have x := adjacent_counts bx
  have y := adjacent_counts by'
  rw [len, sum] at x
  by_cases low : z = a
  · subst z; omega
  by_cases high : z = a+1
  · subst z; omega
  have nx : z ∉ xs := fun m => by have := bx z m; omega
  have ny : z ∉ ys := fun m => by have := by' z m; omega
  rw [List.count_eq_zero_of_not_mem nx, List.count_eq_zero_of_not_mem ny]

/-- Each entry's distances from the two ends cannot exceed the
    corresponding distances of the full sum from its extremes. -/
private theorem distances (p : Realises n lo hi s xs) {x : Nat} (m : x ∈ xs) :
    x-lo ≤ s-n*lo ∧ hi-x ≤ n*hi-s := by
  have perm := List.perm_cons_erase m
  have len : n = (xs.erase x).length+1 := p.1.symm.trans perm.length_eq
  have sum : s = x+(xs.erase x).sum := p.2.1.symm.trans perm.sum_nat
  have other := sum_bounds (xs := xs.erase x) (lo := lo) (hi := hi)
    (fun y my => p.2.2 y (perm.mem_iff.mpr (List.mem_cons_of_mem _ my)))
  rw [len, sum, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
  omega

private theorem short (small : n ≤ 1)
    (p : Realises n lo hi s xs) (q : Realises n lo hi s ys) : xs.Perm ys := by
  have len := p.1.trans q.1.symm
  have sum := p.2.1.trans q.2.1.symm
  have lx := p.1
  cases xs with
  | nil =>
    have : ys = [] := List.length_eq_zero_iff.mp len.symm
    exact List.Perm.of_eq this.symm
  | cons x xs =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons] at len lx
      have nx : xs = [] := List.length_eq_zero_iff.mp (by omega)
      have ny : ys = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs ys
      simp at sum
      exact List.Perm.of_eq (by simp [sum])

/-- Each of the four small-margin cases guarantees uniqueness up to order. -/
theorem perm_of_small (small : margin n lo hi s ≤ 1)
    (p : Realises n lo hi s xs) (q : Realises n lo hi s ys) : xs.Perm ys := by
  by_cases few : n ≤ 1
  · exact short few p q
  have len := p.1.trans q.1.symm
  have sum := p.2.1.trans q.2.1.symm
  unfold margin at small
  by_cases near : hi-lo ≤ 1 ∨ s-n*lo ≤ 1
  · apply adjacent (a := lo) _ _ len sum
    · intro x m
      have := distances p m
      have := p.2.2 x m
      omega
    · intro y m
      have := distances q m
      have := q.2.2 y m
      omega
  · have far : n*hi-s ≤ 1 := by omega
    apply adjacent (a := hi-1) _ _ len sum
    · intro x m
      have := distances p m
      have := p.2.2 x m
      omega
    · intro y m
      have := distances q m
      have := q.2.2 y m
      omega

private theorem interior_pair {x y : Nat} (xy : x ≤ y)
    (left : lo < x) (right : y < hi) (tail : Realises n lo hi s xs) :
    ∃ us vs, Realises (n+2) lo hi (x+y+s) us ∧
      Realises (n+2) lo hi (x+y+s) vs ∧ ¬ us.Perm vs := by
  refine ⟨x::y::xs, (x-1)::(y+1)::xs, ?_, ?_, ?_⟩
  · exact ⟨by simp [tail.1], by simp [tail.2.1, Nat.add_assoc],
      List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_cons.mpr ⟨by omega, tail.2.2⟩⟩⟩
  · exact ⟨by simp [tail.1], by simp [tail.2.1]; omega,
      List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_cons.mpr ⟨by omega, tail.2.2⟩⟩⟩
  · intro perm
    have same := perm.count_eq (x-1)
    simp [show x ≠ x-1 by omega, show y ≠ x-1 by omega,
      show y+1 ≠ x-1 by omega] at same

/-- With all four margins at least two, choose two interior entries
    and move one unit from the smaller to the larger. -/
theorem two_of_large (large : 2 ≤ margin n lo hi s) :
    ∃ us vs, Realises n lo hi s us ∧ Realises n lo hi s vs ∧ ¬ us.Perm vs := by
  unfold margin at large
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  rw [Nat.add_mul, Nat.add_mul] at large
  have wide : lo+1 ≤ hi-1 := by omega
  have room := Nat.mul_le_mul_left m (show lo ≤ hi by omega)
  obtain ⟨x, t, lx, hx, lt, ht, eq⟩ :=
    distribute (s := s) wide
      (show lo+1 + m*lo ≤ hi-1 + m*hi by omega) (by omega) (by omega)
  obtain ⟨y, r, ly, hy, lr, hr, eq'⟩ := distribute wide room lt ht
  obtain ⟨xs, tail⟩ := (exists_iff (n := m) (lo := lo) (hi := hi) (s := r)).mpr ⟨lr, hr⟩
  by_cases xy : x ≤ y
  · rw [show s = x+y+r by omega]
    exact interior_pair xy (by omega) (by omega) tail
  · rw [show s = y+x+r by omega]
    exact interior_pair (by omega : y ≤ x) (by omega) (by omega) tail

/-- Feasibility and uniqueness of the bounded sum are decided by its
    two extremes and the minimum of the four margins. -/
theorem unique_iff :
    Unique n lo hi s ↔ n*lo ≤ s ∧ s ≤ n*hi ∧ margin n lo hi s ≤ 1 := by
  constructor
  · rintro ⟨xs, p, only⟩
    refine ⟨(bounds p).1, (bounds p).2, ?_⟩
    by_cases small : margin n lo hi s ≤ 1
    · exact small
    obtain ⟨u, v, pu, pv, ne⟩ := two_of_large (show 2 ≤ margin n lo hi s by omega)
    exact (ne ((only u pu).trans (only v pv).symm)).elim
  · rintro ⟨low, high, small⟩
    obtain ⟨xs, p⟩ := exists_iff.mpr ⟨low, high⟩
    exact ⟨xs, p, fun _ q => perm_of_small small q p⟩

theorem unique_of_feasible (low : n*lo ≤ s) (high : s ≤ n*hi) :
    Unique n lo hi s ↔ margin n lo hi s ≤ 1 := by
  simp [unique_iff, low, high]

end PrimeGeometry.Squares.ReadingRectangle
