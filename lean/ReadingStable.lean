import Readings

/-!
# Stabilisation of the reading minimum

At total cost r, only the first r positions can carry raise terms and
only the last r can clip repeats. Once k reaches 2r the two ends are
disjoint and the entire middle can be represented by position r.
Raw offsets may change with height, but agreement at corresponding
positions is preserved for every rival of the same total cost.

In fact the minimum stabilises one row earlier. At height 2r−1, use
r−1 as a substitute for a middle reading. The only extra raise term
possible there has odd weight, so agreement still forces equal repeat totals.
-/

namespace PrimeGeometry.Squares.ReadingStable

open ReadingSharp (Identifies)
open Readings (Minimum)

variable {k l i j r n : Nat} {H V h v xs : List Nat}

/-- Keep the distance from the relevant end, choosing r in the middle
    when possible and r−1 at height 2r−1. -/
def move (r k l i : Nat) : Nat :=
  if i < r then i else if k-i < r then l-(k-i) else min r (l-r)

theorem coordinates (hk : 2*r ≤ k) (hl : 2*r ≤ l) (hi : i ≤ k) :
    move r k l i ≤ l ∧ min i r = min (move r k l i) r ∧
      min (k-i) r = min (l-move r k l i) r := by
  unfold move
  split
  · omega
  · split <;> omega

private theorem upper_eq (small : h.sum ≤ r) (left : min i r = min j r) :
    upper i h = upper j h := by
  induction h with
  | nil => rfl
  | cons a t ih =>
    rw [List.sum_cons] at small
    rw [upper, upper, ih (by omega)]
    split <;> split <;> omega

private theorem lower_eq (small : v.sum ≤ r) (right : min (k-i) r = min (l-j) r)
    (hi : i ≤ k) (hj : j ≤ l) : lower k i v = lower l j v := by
  induction v with
  | nil => rfl
  | cons d t ih =>
    rw [List.sum_cons] at small
    rw [lower, lower, ih (by omega)]
    omega

/-- The two truncated coordinates suffice to preserve agreement.
    Neither the target nor the rival needs positive entries here. -/
theorem agreement (cost : h.sum + v.sum = H.sum + V.sum) (budget : H.sum + V.sum ≤ r)
    (hk : r ≤ k) (hl : r ≤ l) (hi : i ≤ k) (hj : j ≤ l)
    (left : min i r = min j r) (right : min (k-i) r = min (l-j) r) :
    offset k h v i = offset k H V i ↔ offset l h v j = offset l H V j := by
  have a := offset_identity (h := h) (v := v) (by omega) hi
  have b := offset_identity (h := H) (v := V) (by omega) hi
  have c := offset_identity (h := h) (v := v) (by omega) hj
  have d := offset_identity (h := H) (v := V) (by omega) hj
  rw [upper_eq (by omega) left, lower_eq (by omega) right hi hj] at a
  rw [upper_eq (by omega) left, lower_eq (by omega) right hi hj] at b
  omega

theorem move_agreement (cost : h.sum + v.sum = H.sum + V.sum) (budget : H.sum + V.sum ≤ r)
    (hk : 2*r ≤ k) (hl : 2*r ≤ l) (hi : i ≤ k) :
    offset k h v i = offset k H V i ↔
      offset l h v (move r k l i) = offset l H V (move r k l i) := by
  obtain ⟨valid, left, right⟩ := coordinates hk hl hi
  exact agreement cost budget (by omega) (by omega) hi valid left right

/-- The only raise that could be active at r−1 costs the whole budget. -/
private theorem edge (small : h.sum ≤ r) :
    upper (r-1) h = 0 ∨ upper (r-1) h = 2*r-1 := by
  induction h with
  | nil => exact .inl rfl
  | cons a t ih =>
    rw [List.sum_cons] at small
    rw [upper]
    split
    · have quiet := (upper_zero (r-1) t).mpr (fun _ m => by have := cost_le m; omega)
      omega
    · rw [Nat.zero_add]
      exact ih (by omega)

/-- At r−1 no repeats are clipped. An odd raise term cannot imitate
    a change in twice the repeat total. This single position carries
    at least as much information as an ordinary middle reading. -/
private theorem substitute (cost : h.sum + v.sum = H.sum + V.sum)
    (budget : H.sum + V.sum ≤ r) (hl : 2*r-1 ≤ l)
    (left : r ≤ i) (right : i+r ≤ k)
    (same : offset l h v (r-1) = offset l H V (r-1)) :
    offset k h v i = offset k H V i := by
  have a := offset_identity (h := h) (v := v) (k := k) (i := i) (by omega) (by omega)
  have b := offset_identity (h := H) (v := V) (k := k) (i := i) (by omega) (by omega)
  have c := offset_identity (h := h) (v := v) (k := l) (i := r-1) (by omega) (by omega)
  have d := offset_identity (h := H) (v := V) (k := l) (i := r-1) (by omega) (by omega)
  have no {u : List Nat} (bound : u.sum ≤ r) :
      upper i u = 0 ∧ lower k i u = 0 ∧ lower l (r-1) u = 0 := by
    rw [upper_zero,lower_zero,lower_zero]
    exact ⟨fun _ m => by have := cost_le m; omega,
      fun _ m => by have := cost_le m; omega, fun _ m => by have := cost_le m; omega⟩
  have u := no (u := h) (by omega)
  have w := no (u := H) (by omega)
  have p := no (u := v) (by omega)
  have q := no (u := V) (by omega)
  rcases edge (h := h) (r := r) (by omega) with e | e <;>
    rcases edge (h := H) (r := r) (by omega) with f | f <;> omega

private theorem weak_coordinates (hk : 2*r-1 ≤ k) (hl : 2*r-1 ≤ l) (hi : i ≤ k) :
    move r k l i ≤ l ∧ min (k-i) r = min (l-move r k l i) r ∧
      (min i r = min (move r k l i) r ∨ (move r k l i = r-1 ∧ r ≤ i ∧ i+r ≤ k)) := by
  unfold move
  split
  · omega
  · split <;> omega

/-- Transport a whole identifying list. Repeated central readings may
    coincide, but the mapped list keeps exactly the original length. -/
theorem transport (budget : H.sum + V.sum ≤ r) (hk : 2*r-1 ≤ k) (hl : 2*r-1 ≤ l)
    (id : Identifies k H V xs) : Identifies l H V (xs.map (move r k l)) := by
  constructor
  · intro j m
    obtain ⟨i, mi, rfl⟩ := List.mem_map.mp m
    exact (weak_coordinates hk hl (id.1 i mi)).1
  · intro h v cost ph pv agree
    refine id.2 h v cost ph pv ?_
    intro i mi
    have hi := id.1 i mi
    have same := agree _ (List.mem_map_of_mem mi)
    obtain ⟨hj, right, left | ⟨eq, lo, high⟩⟩ := weak_coordinates hk hl hi
    · exact (agreement cost budget (by omega) (by omega) hi hj left right).mpr same
    · rw [eq] at same
      exact substitute cost budget hl lo high same

private theorem transfer (budget : H.sum + V.sum ≤ r) (hk : 2*r-1 ≤ k) (hl : 2*r-1 ≤ l)
    (m : Minimum k H V n) : Minimum l H V n := by
  obtain ⟨⟨xs, id, len⟩, low⟩ := m
  refine ⟨⟨_, transport budget hk hl id, by simpa using len⟩, ?_⟩
  intro ys test
  simpa using low _ (transport budget hl hk test)

/-- The exact minimum stabilises by twice the cost minus one. -/
theorem minimum_iff_early (hk : 2*(H.sum + V.sum)-1 ≤ k) (hl : 2*(H.sum + V.sum)-1 ≤ l) :
    Minimum k H V n ↔ Minimum l H V n :=
  ⟨transfer (Nat.le_refl _) hk hl, transfer (Nat.le_refl _) hl hk⟩

/-- Any two heights at least twice the cost have the same exact minimum. -/
theorem minimum_iff (hk : 2*(H.sum + V.sum) ≤ k) (hl : 2*(H.sum + V.sum) ≤ l) :
    Minimum k H V n ↔ Minimum l H V n :=
  minimum_iff_early (by omega) (by omega)

/-- To compute the minimum at a taller height it suffices to use 2r. -/
theorem stable (hk : 2*(H.sum + V.sum) ≤ k) :
    Minimum k H V n ↔ Minimum (2*(H.sum + V.sum)) H V n :=
  minimum_iff hk (Nat.le_refl _)

private theorem tiny (p : ∀ x ∈ h, 0 < x) (small : h.sum ≤ 2) :
    h = [] ∨ h = [1] ∨ h = [2] ∨ h = [1,1] := by
  cases h with
  | nil => simp
  | cons x t =>
    cases t with
    | nil => simp at p small ⊢; omega
    | cons y u =>
      simp only [List.forall_mem_cons] at p
      simp only [List.sum_cons] at small
      have empty : u = [] := List.eq_nil_iff_forall_not_mem.mpr (by
        intro z m
        have := cost_le m
        have := p.2.2 z m
        omega)
      simp [empty]
      omega

/-- A uniform threshold of 2r−2 fails already at r=2. At height two
    each position misses a rival. At height three position one suffices. -/
theorem sharp : Minimum 2 [1] [1] 2 ∧ Minimum 3 [1] [1] 1 := by
  constructor
  · constructor
    · refine ⟨[0,1], ⟨by decide, ?_⟩, rfl⟩
      intro h v cost ph pv same
      have eq0 := same 0 (by simp)
      have eq1 := same 1 (by simp)
      have total : h.sum + v.sum = 2 := by simpa using cost
      rcases tiny ph (by omega) with rfl | rfl | rfl | rfl <;>
        rcases tiny pv (by omega) with rfl | rfl | rfl | rfl <;>
        revert total eq0 eq1 <;> decide
    · intro xs id
      have zero : 0 ∈ xs := by
        apply Classical.byContradiction
        intro miss
        have bad : ([] : List Nat).Perm [1] := by
          refine (id.2 [] [2] (by decide) (by simp) (by simp) ?_).1
          intro i m
          have hi := id.1 i m
          have nz : i ≠ 0 := fun e => miss (e ▸ m)
          have : i = 1 ∨ i = 2 := by omega
          rcases this with rfl | rfl <;> decide
        have := bad.length_eq
        simp at this
      have one : 1 ∈ xs := by
        apply Classical.byContradiction
        intro miss
        have bad : ([] : List Nat).Perm [1] := by
          refine (id.2 [2] [] (by decide) (by simp) (by simp) ?_).2
          intro i m
          have hi := id.1 i m
          have ne : i ≠ 1 := fun e => miss (e ▸ m)
          have : i = 0 ∨ i = 2 := by omega
          rcases this with rfl | rfl <;> decide
        have := bad.length_eq
        simp at this
      have nd : [0,1].Nodup := by decide
      exact nd.length_le_of_subset (by simp [List.cons_subset,zero,one])
  · constructor
    · refine ⟨[1], ⟨by decide, ?_⟩, rfl⟩
      intro h v cost ph pv same
      have eq1 := same 1 (by simp)
      have total : h.sum + v.sum = 2 := by simpa using cost
      rcases tiny ph (by omega) with rfl | rfl | rfl | rfl <;>
        rcases tiny pv (by omega) with rfl | rfl | rfl | rfl <;>
        revert total eq1 <;> decide
    · intro xs id
      apply List.length_pos_iff.mpr
      intro empty
      subst xs
      have := (id.2 [2] [] (by decide) (by simp) (by simp) (by simp)).2.length_eq
      simp at this

end PrimeGeometry.Squares.ReadingStable
