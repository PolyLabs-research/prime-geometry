import ReadingWindows

/-!
# Lower bounds for tied raises and consecutive repeats

Take two raises a,a and repeats b,b+1, with a and b at least two.
Three distinct positions are forced. A fourth is needed when a unit
raise and a longer repeat can mimic all three readings.
-/

namespace PrimeGeometry.Squares.ReadingJump

open ReadingSharp

variable {k a b : Nat} {xs : List Nat}

/-- The two disjoint cap windows and an early reading before a. -/
theorem windows (ha : 2 ≤ a) (hb : 2 ≤ b) (fit : 2*a + 2*b + 1 ≤ k)
    (id : Identifies k [a,a] [b,b+1] xs) :
    (∃ p ∈ xs, p < a) ∧ (∃ y ∈ xs, b ≤ k-y ∧ k-y ≤ b+1) ∧
      (∃ z ∈ xs, 0 < k-z ∧ k-z < b) := by
  have ok : [a,a].sum + [b,b+1].sum ≤ k := by simp; omega
  have ph : ∀ x ∈ [a,a], 0 < x := by simp; omega
  have pv : ∀ x ∈ [b,b+1], 0 < x := by simp; omega
  exact ⟨first_raise ha (by simp; omega) pv ok id,
    ReadingWindows.closed_interval (x := b) (y := b+1) (by simp) (by simp) (by omega)
      pv ok (ReadingWindows.restrict ph id),
    first_repeat hb ph (by simp) ok id⟩

/-- Splitting a raise, splitting the smaller repeat and separating
    the two repeats each require a different position. -/
theorem necessary_three (ha : 2 ≤ a) (hb : 2 ≤ b) (fit : 2*a + 2*b + 1 ≤ k)
    (id : Identifies k [a,a] [b,b+1] xs) : 3 ≤ xs.length := by
  obtain ⟨⟨p,mp,hp⟩, ⟨y,my,ly,hy⟩, ⟨z,mz,lz,hz⟩⟩ := windows ha hb fit id
  have nd : [p,y,z].Nodup := by simp; omega
  have sub : [p,y,z] ⊆ xs := by simp [List.cons_subset, mp, my, mz]
  exact nd.length_le_of_subset sub

/-- Moving one unit between the tied raises changes positions a−1 and a only. -/
theorem raise_boundary (ha : 2 ≤ a) (hb : 2 ≤ b) (fit : 2*a + 2*b + 1 ≤ k)
    (id : Identifies k [a,a] [b,b+1] xs) : ∃ i ∈ xs, i = a-1 ∨ i = a := by
  have ok : [a,a].sum + [b,b+1].sum ≤ k := by simp; omega
  have cost : [a-1,a+1].sum + [b,b+1].sum = [a,a].sum + [b,b+1].sum := by
    simp; omega
  apply Classical.byContradiction
  intro miss
  have same : [a-1,a+1].Perm [a,a] := by
    refine (id.2 _ _ cost (by simp; omega) (by simp; omega) ?_).1
    intro i m
    have valid := id.1 i m
    have p := offset_identity ok valid
    have q := offset_identity (k := k) (h := [a-1,a+1]) (v := [b,b+1]) (by omega) valid
    have out : ¬ (i = a-1 ∨ i = a) := fun eq => miss ⟨i,m,eq⟩
    have eq : upper i [a-1,a+1] = upper i [a,a] := by
      simp only [upper]
      split <;> split <;> split <;> omega
    rw [eq] at q
    omega
  have bad := same.count_eq a
  simp [show a-1 ≠ a by omega] at bad

/-- The rival with one unit raise and repeats b,2a+b matches at a−1
    and all caps at most b+1 whenever the larger repeat fits at a−1. -/
theorem transfer (ha : 2 ≤ a) (hb : 2 ≤ b) (fit : 2*a + 2*b + 1 ≤ k)
    (wide : a-1 + (2*a+b) ≤ k) (id : Identifies k [a,a] [b,b+1] xs) :
    ∃ i ∈ xs, i ≠ a-1 ∧ b+1 < k-i := by
  have ok : [a,a].sum + [b,b+1].sum ≤ k := by simp; omega
  have cost : [1].sum + [b,2*a+b].sum = [a,a].sum + [b,b+1].sum := by simp; omega
  apply Classical.byContradiction
  intro miss
  have same : [1].Perm [a,a] := by
    refine (id.2 _ _ cost (by simp) (by simp; omega) ?_).1
    intro i m
    have valid := id.1 i m
    have p := offset_identity ok valid
    have q := offset_identity (k := k) (h := [1]) (v := [b,2*a+b]) (by omega) valid
    have out : ¬ (i ≠ a-1 ∧ b+1 < k-i) := fun h => miss ⟨i,m,h⟩
    simp only [upper, lower, List.sum_cons, List.sum_nil] at p q
    split at p <;> split at q <;> omega
  have := same.length_eq
  simp at this

/-- The early reading is either before a−1, in which case the tied
    raises need a boundary reading too, or at a−1, when the transfer
    forces a second reading outside the two repeat windows. -/
theorem necessary_four (ha : 2 ≤ a) (hb : 2 ≤ b) (fit : 2*a + 2*b + 1 ≤ k)
    (wide : a-1 + (2*a+b) ≤ k) (id : Identifies k [a,a] [b,b+1] xs) :
    4 ≤ xs.length := by
  obtain ⟨⟨p,mp,hp⟩, ⟨y,my,ly,hy⟩, ⟨z,mz,lz,hz⟩⟩ := windows ha hb fit id
  have other : ∃ q ∈ xs, q ≠ p ∧ b+1 < k-q := by
    by_cases eq : p = a-1
    · rw [eq]
      exact transfer ha hb fit wide id
    · obtain ⟨q,mq,hq⟩ := raise_boundary ha hb fit id
      exact ⟨q,mq,by omega,by omega⟩
  obtain ⟨q,mq,neq,hq⟩ := other
  have nd : [p,q,y,z].Nodup := by simp; omega
  have sub : [p,q,y,z] ⊆ xs := by simp [List.cons_subset, mp, mq, my, mz]
  exact nd.length_le_of_subset sub

/-- The lower bound changes by one as the surplus gap g increases. -/
theorem lower {g : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (height : k = 2*a+2*b+1+g) (id : Identifies k [a,a] [b,b+1] xs) :
    (if a ≤ b+2+g then 4 else 3) ≤ xs.length := by
  split
  · exact necessary_four ha hb (by omega) (by omega) id
  · exact necessary_three ha hb (by omega) id

end PrimeGeometry.Squares.ReadingJump
