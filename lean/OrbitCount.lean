import Stride

/-!
# Counting simultaneous phases

A finite list of distinct states closed under a map splits into orbits
when all states have the same least positive period. The representative
list below records each orbit once. No ordering of states is required.
-/

namespace PrimeGeometry.OrbitCount

open PrimeGeometry.Stride

variable {α : Type}

/-- One period, starting at the given phase. -/
def orbit (f : α → α) (x : α) (P : Nat) : List α :=
  (List.range P).map (fun k => run f k x)

theorem run_mem {f : α → α} {xs : List α} (hc : ∀ x ∈ xs, f x ∈ xs)
    {x : α} (hx : x ∈ xs) (k : Nat) : run f k x ∈ xs := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (hc x hx)

/-- The set of return times is independent of the starting phase. -/
theorem return_shift (f : α → α) (x : α) {P i : Nat}
    (closed : run f P x = x) (hi : i ≤ P) (k : Nat) :
    run f k (run f i x) = run f i x ↔ run f k x = x := by
  have commute (t : Nat) (y : α) :
      run f t (run f k y) = run f k (run f t y) := by
    rw [← run_add, Nat.add_comm, run_add]
  constructor
  · intro eq
    have inv : run f (P - i) (run f i x) = x := by
      rw [← run_add, Nat.add_sub_of_le hi, closed]
    have back := congrArg (run f (P - i)) eq
    rwa [commute, inv] at back
  · intro eq
    rw [← commute, eq]

/-- Distinct phases in one least period give distinct states. -/
theorem orbit_spec (f : α → α) (x : α) (P : Nat)
    (hp : 0 < P) (period : ∀ k, run f k x = x ↔ P ∣ k) :
    (orbit f x P).Nodup ∧ (orbit f x P).length = P ∧
    (∀ y ∈ orbit f x P, f y ∈ orbit f x P) ∧
    (∀ y ∈ orbit f x P, ∀ k, run f k y = y ↔ P ∣ k) := by
  have closed := (period P).mpr (Nat.dvd_refl P)
  have each (y : α) (hy : y ∈ orbit f x P) (k : Nat) :
      run f k y = y ↔ P ∣ k := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact (return_shift f x closed (Nat.le_of_lt (List.mem_range.mp hi)) k).trans (period k)
  refine ⟨?_, by simp [orbit], ?_, each⟩
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro i j hi hj lt eq
    have pos : 0 < j - i := Nat.sub_pos_of_lt lt
    have same : run f (j - i) (run f i x) = run f i x := by
      rw [← run_add, Nat.add_sub_of_le (Nat.le_of_lt lt)]
      exact eq.symm
    have dvd := (each _ (List.mem_map.mpr ⟨i, hi, rfl⟩) _).mp same
    exact Nat.not_lt_of_ge (Nat.le_of_dvd pos dvd)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (List.mem_range.mp hj))
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    have lt := List.mem_range.mp hi
    have shift : run f (i + 1) x = f (run f i x) := by rw [run_add]; rfl
    apply List.mem_map.mpr
    by_cases last : i + 1 = P
    · refine ⟨0, List.mem_range.mpr hp, ?_⟩
      rw [← shift, last, closed]; rfl
    · exact ⟨i + 1, List.mem_range.mpr (by omega), shift⟩

/-- Choose one representative per orbit. In particular the common
    period divides the count exactly, including for an empty list. -/
theorem orbit_count (f : α → α) (xs : List α) (P : Nat)
    (hn : xs.Nodup) (hc : ∀ x ∈ xs, f x ∈ xs) (hp : 0 < P)
    (period : ∀ x ∈ xs, ∀ k, run f k x = x ↔ P ∣ k) :
    ∃ reps : List α, reps.Nodup ∧ reps.length = xs.length / P ∧
      xs.length = reps.length * P ∧
      (∀ r ∈ reps, r ∈ xs) ∧
      (∀ x ∈ xs, ∃ r ∈ reps, ∃ t, run f t r = x) ∧
      (∀ r ∈ reps, ∀ s ∈ reps, ∀ t, run f t r = s → r = s) := by
  classical
  by_cases empty : xs = []
  · exact ⟨[], by simp [empty]⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs empty
  let first := orbit f x P
  have here : x ∈ first := List.mem_map.mpr ⟨0, List.mem_range.mpr hp, rfl⟩
  obtain ⟨nf, lf, cf, _⟩ := orbit_spec f x P hp (period x hx)
  have sub (z : α) (hz : z ∈ first) : z ∈ xs := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact run_mem hc hx i
  let rest := xs.filter (fun z => decide (z ∉ first))
  have mem (z : α) : z ∈ rest ↔ z ∈ xs ∧ z ∉ first := by simp [rest]
  have nr : rest.Nodup := List.Pairwise.filter _ hn
  have cr : ∀ z ∈ rest, f z ∈ rest := by
    intro z hz
    obtain ⟨inside, outside⟩ := (mem z).mp hz
    refine (mem _).mpr ⟨hc z inside, fun bad => outside ?_⟩
    have back := run_mem cf bad (P - 1)
    have fix := (period z inside P).mpr (Nat.dvd_refl P)
    change run f (P - 1 + 1) z ∈ first at back
    rwa [Nat.sub_add_cancel hp, fix] at back
  have both : (first ++ rest).Nodup := by
    refine List.nodup_append.mpr ⟨nf, nr, ?_⟩
    rintro a ha b hb rfl
    exact ((mem a).mp hb).2 ha
  have split : xs.Perm (first ++ rest) := by
    apply (List.perm_ext_iff_of_nodup hn both).mpr
    intro z
    rw [List.mem_append, mem]
    by_cases h : z ∈ first
    · simp [h, sub z h]
    · simp [h]
  have size : xs.length = P + rest.length := by
    rw [split.length_eq, List.length_append, show first.length = P from lf]
  obtain ⟨rs, nd, _, length, members, cover, unique⟩ :=
    orbit_count f rest P nr cr hp (fun z hz => period z ((mem z).mp hz).1)
  have count : xs.length = (x :: rs).length * P := by
    rw [size, length, List.length_cons, Nat.succ_mul, Nat.add_comm]
  refine ⟨x :: rs, ?_, by rw [count, Nat.mul_div_cancel _ hp], count, ?_, ?_, ?_⟩
  · apply List.nodup_cons.mpr
    exact ⟨fun h => ((mem x).mp (members x h)).2 here, nd⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · exact hx
    · exact ((mem r).mp (members r h)).1
  · intro z hz
    by_cases h : z ∈ first
    · obtain ⟨t, _, eq⟩ := List.mem_map.mp h
      exact ⟨x, .head _, t, eq⟩
    · obtain ⟨r, hr, ht⟩ := cover z ((mem z).mpr ⟨hz, h⟩)
      exact ⟨r, .tail _ hr, ht⟩
  · intro r hr s hs t eq
    rcases List.mem_cons.mp hr with rfl | hr' <;> rcases List.mem_cons.mp hs with rfl | hs'
    · rfl
    · exact False.elim (((mem s).mp (members s hs')).2 (eq ▸ run_mem cf here t))
    · have bad : s ∈ rest := eq ▸ run_mem cr (members r hr') t
      exact False.elim (((mem s).mp bad).2 here)
    · exact unique r hr' s hs' t eq
termination_by xs.length
decreasing_by
  change rest.length < xs.length
  omega

variable {β : Type}

/-- All indexed choices of a phase and a pattern, before identifying shifts. -/
def pairs (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x, y)))

theorem mem_pairs (xs : List α) (ys : List β) (p : α × β) :
    p ∈ pairs xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  cases p
  simp [pairs]

theorem length_pairs (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp [pairs, Nat.succ_mul, Nat.add_comm] at ih ⊢
    exact ih

theorem pairs_nodup (xs : List α) (ys : List β) (hx : xs.Nodup) (hy : ys.Nodup) :
    (pairs xs ys).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.mp hx
    rw [pairs, List.flatMap_cons, List.nodup_append]
    refine ⟨List.Pairwise.map _ (by simp) hy, ih nd, ?_⟩
    rintro p hp q hq rfl
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
    exact out ((mem_pairs xs ys (x, y)).mp hq).1

end PrimeGeometry.OrbitCount
