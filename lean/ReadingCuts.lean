import Readings

/-!
# The cut test for the exact number of readings

For each competing repeat total U the two sides of k-U can be
solved independently. Here we prove the semantic recurrence,
before optimising its states.
-/

namespace PrimeGeometry.Squares.ReadingCuts

open ReadingSharp Readings

variable {k U n : Nat} {H V h v xs l r : List Nat}

def Left (k : Nat) (H V : List Nat) (U : Nat) (l h : List Nat) : Prop :=
  h.sum + U = H.sum + V.sum ∧ (∀ x ∈ h, 0 < x) ∧
  ∀ i ∈ l, offset k H V i + i^2 = k^2 + 2*U + upper i h

def Right (k : Nat) (H V : List Nat) (U : Nat) (r v : List Nat) : Prop :=
  v.sum = U ∧ (∀ x ∈ v, 0 < x) ∧
  ∀ i ∈ r, offset k H V i + i^2 + lower k i v = k^2 + 2*U

def Here (k U : Nat) (l r : List Nat) : Prop :=
  (∀ i ∈ l, i+U ≤ k) ∧ (∀ i ∈ r, k < i+U)

theorem split_iff (fit : H.sum + V.sum ≤ k)
    (valid : ∀ i ∈ l ++ r, i ≤ k) (atCut : Here k U l r)
    (cost : h.sum + v.sum = H.sum + V.sum) (total : v.sum = U)
    (ph : ∀ a ∈ h, 0 < a) (pv : ∀ a ∈ v, 0 < a) :
    (∀ i ∈ l ++ r, offset k h v i = offset k H V i) ↔
      Left k H V U l h ∧ Right k H V U r v := by
  have room : h.sum + v.sum ≤ k := by omega
  have early : ∀ i ∈ l, offset k h v i + i^2 = k^2 + 2*U + upper i h := by
    intro i m
    have hi := atCut.1 i m
    have z := (lower_zero k i v).mpr (fun _ mem => by have := cost_le mem; omega)
    have := offset_identity room (i := i) (by omega)
    omega
  have late : ∀ i ∈ r, offset k h v i + i^2 + lower k i v = k^2 + 2*U := by
    intro i m
    have hi := atCut.2 i m
    have z := (upper_zero i h).mpr (fun _ mem => by have := cost_le mem; omega)
    have := offset_identity room (valid i (List.mem_append_right _ m))
    omega
  constructor
  · intro eq
    refine ⟨⟨by omega, ph, ?_⟩, ⟨total, pv, ?_⟩⟩
    · intro i m
      rw [← eq i (List.mem_append_left _ m)]
      exact early i m
    · intro i m
      rw [← eq i (List.mem_append_right _ m)]
      exact late i m
  · rintro ⟨a, b⟩ i m
    rcases List.mem_append.mp m with m | m
    · have := a.2.2 i m
      have := early i m
      omega
    · have := b.2.2 i m
      have := late i m
      omega

/-- At the true total both sides must be unique. Everywhere else
    at least one of the two independent problems must be infeasible. -/
def Safe (k : Nat) (H V : List Nat) (U : Nat) (l r : List Nat) : Prop :=
  if U = V.sum then
    (∀ h, Left k H V U l h → h.Perm H) ∧ (∀ v, Right k H V U r v → v.Perm V)
  else
    (¬ ∃ h, Left k H V U l h) ∨ (¬ ∃ v, Right k H V U r v)

theorem safe_iff (fit : H.sum + V.sum ≤ k)
    (ph : ∀ a ∈ H, 0 < a) (pv : ∀ a ∈ V, 0 < a)
    (valid : ∀ i ∈ l ++ r, i ≤ k) (atCut : Here k U l r) :
    Safe k H V U l r ↔ ∀ h v, Left k H V U l h → Right k H V U r v →
      h.Perm H ∧ v.Perm V := by
  unfold Safe
  split
  · next e =>
      have target := (split_iff fit valid atCut rfl e.symm ph pv).mp (fun _ _ => rfl)
      exact ⟨fun p h v a b => ⟨p.1 h a, p.2 v b⟩,
        fun f => ⟨fun h a => (f h V a target.2).1, fun v b => (f H v target.1 b).2⟩⟩
  · next ne =>
      constructor
      · intro p h v a b
        exact (p.elim (fun t => t ⟨h,a⟩) (fun t => t ⟨v,b⟩)).elim
      · intro f
        by_cases ex : ∃ h, Left k H V U l h
        · obtain ⟨h,a⟩ := ex
          right
          rintro ⟨v,b⟩
          exact ne (b.1.symm.trans (f h v a b).2.sum_nat)
        · exact .inl ex

def Edge (k : Nat) (H V l r : List Nat) : Prop :=
  ∀ U ≤ H.sum + V.sum, Here k U l r → Safe k H V U l r

/-- Check the current gap, then move one reading from right to left. -/
def Path (k : Nat) (H V l : List Nat) : List Nat → Prop
  | [] => Edge k H V l []
  | i :: rest => Edge k H V l (i::rest) ∧ Path k H V (l ++ [i]) rest

private theorem edge_of_id (fit : H.sum + V.sum ≤ k)
    (ph : ∀ a ∈ H, 0 < a) (pv : ∀ a ∈ V, 0 < a)
    (id : Identifies k H V (l ++ r)) : Edge k H V l r := by
  intro U _ atCut
  apply (safe_iff fit ph pv id.1 atCut).mpr
  intro h v a b
  have cost : h.sum + v.sum = H.sum + V.sum := by have := a.1; have := b.1; omega
  exact id.2 h v cost a.2.1 b.2.1
    ((split_iff fit id.1 atCut cost b.1 a.2.1 b.2.1).mpr ⟨a,b⟩)

private theorem forwards (fit : H.sum + V.sum ≤ k)
    (ph : ∀ a ∈ H, 0 < a) (pv : ∀ a ∈ V, 0 < a)
    (id : Identifies k H V (l ++ r)) : Path k H V l r := by
  induction r generalizing l with
  | nil => exact edge_of_id fit ph pv id
  | cons i rest ih =>
    exact ⟨edge_of_id fit ph pv id, ih (by simpa using id)⟩

private theorem finish (fit : H.sum + V.sum ≤ k)
    (ph : ∀ a ∈ H, 0 < a) (pv : ∀ a ∈ V, 0 < a)
    (valid : ∀ i ∈ l ++ r, i ≤ k)
    (cost : h.sum + v.sum = H.sum + V.sum) (a : ∀ x ∈ h, 0 < x) (b : ∀ x ∈ v, 0 < x)
    (agree : ∀ i ∈ l ++ r, offset k h v i = offset k H V i)
    (edge : Edge k H V l r) (cut : Here k v.sum l r) :
    h.Perm H ∧ v.Perm V := by
  have ok := edge v.sum (by omega) cut
  obtain ⟨p,q⟩ := (split_iff fit valid cut cost rfl a b).mp agree
  exact (safe_iff fit ph pv valid cut).mp ok h v p q

private theorem backwards (fit : H.sum + V.sum ≤ k)
    (ph : ∀ a ∈ H, 0 < a) (pv : ∀ a ∈ V, 0 < a)
    (valid : ∀ i ∈ l ++ r, i ≤ k) (sorted : r.Pairwise (· ≤ ·))
    (path : Path k H V l r)
    (cost : h.sum + v.sum = H.sum + V.sum) (a : ∀ x ∈ h, 0 < x) (b : ∀ x ∈ v, 0 < x)
    (early : ∀ i ∈ l, i+v.sum ≤ k)
    (agree : ∀ i ∈ l ++ r, offset k h v i = offset k H V i) :
    h.Perm H ∧ v.Perm V := by
  induction r generalizing l with
  | nil => exact finish fit ph pv valid cost a b agree path ⟨early, by simp⟩
  | cons i rest ih =>
    rw [Path] at path
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    by_cases hi : i+v.sum ≤ k
    · apply ih (by simpa using valid) tail path.2 _ (by simpa using agree)
      simp only [List.mem_append, List.mem_singleton]
      grind
    · refine finish fit ph pv valid cost a b agree path.1 ⟨early, ?_⟩
      intro j m
      rcases List.mem_cons.mp m with rfl | m
      · omega
      · have := first j m
        omega

theorem path_iff (fit : H.sum + V.sum ≤ k)
    (ph : ∀ a ∈ H, 0 < a) (pv : ∀ a ∈ V, 0 < a)
    (sorted : xs.Pairwise (· ≤ ·)) :
    Identifies k H V xs ↔ (∀ i ∈ xs, i ≤ k) ∧ Path k H V [] xs :=
  ⟨fun id => ⟨id.1, forwards fit ph pv (by simpa using id)⟩,
   fun p => ⟨p.1, fun _ _ c a b eq => backwards fit ph pv (by simpa using p.1)
      sorted p.2 c a b (by simp) (by simpa using eq)⟩⟩

def Accept (k : Nat) (H V xs : List Nat) : Prop :=
  xs.Pairwise (· ≤ ·) ∧ (∀ i ∈ xs, i ≤ k) ∧ Path k H V [] xs

private theorem ordered (fit : H.sum + V.sum ≤ k)
    (ph : ∀ a ∈ H, 0 < a) (pv : ∀ a ∈ V, 0 < a) (id : Identifies k H V xs) :
    Accept k H V (xs.mergeSort Nat.ble) := by
  have sort : (xs.mergeSort Nat.ble).Pairwise (· ≤ ·) := by
    simpa only [Nat.ble_eq] using List.pairwise_mergeSort (le := Nat.ble)
      (by simp only [Nat.ble_eq]; omega) (by simp only [Bool.or_eq_true, Nat.ble_eq]; omega) xs
  have p := List.mergeSort_perm xs Nat.ble
  refine ⟨sort, (path_iff fit ph pv sort).mp ⟨fun i m => id.1 i (p.mem_iff.mp m), ?_⟩⟩
  exact fun h v c a b eq => id.2 h v c a b (fun i m => eq i (p.mem_iff.mpr m))

/-- The shortest passing path has exactly the minimum raw reading count. -/
theorem minimum_iff (fit : H.sum + V.sum ≤ k)
    (ph : ∀ a ∈ H, 0 < a) (pv : ∀ a ∈ V, 0 < a) :
    Minimum k H V n ↔
      (∃ xs, Accept k H V xs ∧ xs.length = n) ∧
      ∀ xs, Accept k H V xs → n ≤ xs.length := by
  have back : ∀ xs, Accept k H V xs → Identifies k H V xs :=
    fun _ p => (path_iff fit ph pv p.1).mpr p.2
  constructor
  · rintro ⟨⟨xs, id, len⟩, low⟩
    exact ⟨⟨_, ordered fit ph pv id, (List.length_mergeSort xs).trans len⟩,
      fun ys p => low ys (back ys p)⟩
  · rintro ⟨⟨xs, p, len⟩, low⟩
    exact ⟨⟨_, back xs p, len⟩, fun ys id => by simpa using low _ (ordered fit ph pv id)⟩

end PrimeGeometry.Squares.ReadingCuts
