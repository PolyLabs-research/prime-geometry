import ReadingChange

/-!
# A rising minimum at every even surplus from eighteen onwards

The reference raises are 1,a,a and the repeats 2,3. A third reading
just before the tied raises end suffices at small heights. At larger
heights two unit raises and a long repeat can imitate all three readings.
-/

namespace PrimeGeometry.Squares.ReadingEven

open ReadingSharp Readings

variable {a g i k : Nat} {h v xs : List Nat}

/-- Separating the raises 1 and a, splitting the smaller repeat and
separating the two repeats force three disjoint windows. -/
private theorem windows (ha : 6 ≤ a) (fit : 2*a+6 ≤ k)
    (id : Identifies k [1,a,a] [2,3] xs) :
    (∃ p ∈ xs, 1 ≤ p ∧ p < a) ∧ (∃ y ∈ xs, 2 ≤ k-y ∧ k-y ≤ 3) ∧
      (∃ z ∈ xs, 0 < k-z ∧ k-z < 2) := by
  have ok : [1,a,a].sum + [2,3].sum ≤ k := by simp; omega
  have ph : ∀ x ∈ [1,a,a], 0 < x := by simp; omega
  have pv : ∀ x ∈ [2,3], 0 < x := by simp
  exact ⟨between_raises (x:=1) (y:=a) (by simp) (by simp) (by omega) ph pv ok id,
    ReadingWindows.closed_interval (x:=2) (y:=3) (by simp) (by simp) (by decide)
      pv ok (ReadingWindows.restrict ph id),
    first_repeat (by decide) ph (by simp) ok id⟩

/-- Moving one unit between the ties only changes positions a−1 and a. -/
private theorem boundary (ha : 6 ≤ a) (fit : 2*a+6 ≤ k)
    (id : Identifies k [1,a,a] [2,3] xs) : ∃ i ∈ xs, i = a-1 ∨ i = a := by
  have ok : [1,a,a].sum + [2,3].sum ≤ k := by simp; omega
  have cost : [1,a-1,a+1].sum + [2,3].sum = [1,a,a].sum + [2,3].sum := by simp; omega
  apply Classical.byContradiction
  intro miss
  have same : [1,a-1,a+1].Perm [1,a,a] := by
    refine (id.2 _ _ cost (by simp; omega) (by simp) ?_).1
    intro i m
    have p := offset_identity ok (id.1 _ m)
    have q := offset_identity (k:=k) (h:=[1,a-1,a+1]) (v:=[2,3]) (by omega) (id.1 _ m)
    have out : ¬ (i = a-1 ∨ i = a) := fun eq => miss ⟨i,m,eq⟩
    have eq : upper i [1,a-1,a+1] = upper i [1,a,a] := by
      simp only [upper]
      split <;> split <;> split <;> split <;> omega
    rw [eq] at q
    omega
  have bad := same.subset (show a+1 ∈ [1,a-1,a+1] by simp)
  simp at bad
  omega

/-- The alternative with two unit raises agrees at a−1 and all caps
up to three once its longer repeat fits at a−1. -/
private theorem transfer (ha : 6 ≤ a) (fit : 2*a+6 ≤ k) (wide : a-1+(2*a+2) ≤ k)
    (id : Identifies k [1,a,a] [2,3] xs) : ∃ i ∈ xs, i ≠ a-1 ∧ 3 < k-i := by
  have ok : [1,a,a].sum + [2,3].sum ≤ k := by simp; omega
  have cost : [1,1].sum + [2,2*a+2].sum = [1,a,a].sum + [2,3].sum := by simp; omega
  apply Classical.byContradiction
  intro miss
  have same : [1,1].Perm [1,a,a] := by
    refine (id.2 _ _ cost (by simp) (by simp) ?_).1
    intro i m
    have valid := id.1 i m
    have p := offset_identity ok valid
    have q := offset_identity (k:=k) (h:=[1,1]) (v:=[2,2*a+2]) (by omega) valid
    have out : ¬ (i ≠ a-1 ∧ 3 < k-i) := fun e => miss ⟨i,m,e⟩
    have stop : ¬ i < 1 := by omega
    simp only [upper, lower, List.sum_cons, List.sum_nil, stop, ite_false] at p q
    split at p <;> omega
  have := same.length_eq
  simp at this

theorem lower_bound (ha : 6 ≤ a) (height : k = 2*a+6+g)
    (id : Identifies k [1,a,a] [2,3] xs) : (if a ≤ 5+g then 4 else 3) ≤ xs.length := by
  obtain ⟨⟨p,mp,_,hp⟩, ⟨y,my,ly,hy⟩, ⟨z,mz,lz,hz⟩⟩ := windows ha (by omega) id
  split
  · have other : ∃ q ∈ xs, q ≠ p ∧ 3 < k-q := by
      by_cases eq : p = a-1
      · rw [eq]
        exact transfer ha (by omega) (by omega) id
      · obtain ⟨q,mq,hq⟩ := boundary ha (by omega) id
        exact ⟨q,mq,by omega,by omega⟩
    obtain ⟨q,mq,neq,hq⟩ := other
    have nd : [p,q,y,z].Nodup := by simp; omega
    have sub : [p,q,y,z] ⊆ xs := by simp [List.cons_subset, mp, mq, my, mz]
    exact nd.length_le_of_subset sub
  · have nd : [p,y,z].Nodup := by simp; omega
    have sub : [p,y,z] ⊆ xs := by simp [List.cons_subset, mp, my, mz]
    exact nd.length_le_of_subset sub

private theorem active (live : upper i h ≠ 0) :
    ∃ x t, h.Perm (x :: t) ∧ i < x ∧ upper i h + 1 = 2*x + upper i t := by
  induction h with
  | nil => contradiction
  | cons x t ih =>
    rw [upper] at live ⊢
    by_cases ix : i < x
    · exact ⟨x,t,.refl _,ix,by rw [ite_eq_left ix]; omega⟩
    · rw [ite_eq_right ix, Nat.zero_add] at live ⊢
      obtain ⟨y,u,perm,iy,wt⟩ := ih live
      refine ⟨y,x::u,(perm.cons x).trans (.swap _ _ _),iy,?_⟩
      rw [upper, ite_eq_right ix, Nat.zero_add, wt]

private theorem even_quiet (small : h.sum ≤ 2*i+1) (even : upper i h % 2 = 0) :
    upper i h = 0 := by
  apply Classical.byContradiction
  intro live
  obtain ⟨x,t,perm,ix,wt⟩ := active live
  rw [perm.sum_nat, List.sum_cons] at small
  have z := (upper_zero i t).mpr (fun _ m => by have := cost_le m; omega)
  omega

private theorem even_loss (k i : Nat) (v : List Nat) : lower k i v % 2 = 0 := by
  induction v with
  | nil => rfl
  | cons x t ih => rw [lower]; omega

/-- Cap three gives total capped cost five. Cap one then counts two
repeats. Thus one costs two and the other costs at least three. -/
private theorem repeats (ha : 6 ≤ a) (fit : 2*a+6 ≤ k)
    (cost : h.sum + v.sum = 2*a+6) (pv : ∀ x ∈ v, 0 < x)
    (middle : offset k h v (k-3) = offset k [1,a,a] [2,3] (k-3))
    (last : offset k h v (k-1) = offset k [1,a,a] [2,3] (k-1)) :
    ∃ y, 3 ≤ y ∧ v.Perm [2,y] ∧ ∀ j, lower k j v = lower k j [2,y] := by
  have budget : [1,a,a].sum + [2,3].sum ≤ k := by simp; omega
  have ok : h.sum + v.sum ≤ k := by omega
  have tgt := offset_identity budget (i:=k-3) (by omega)
  have rival := offset_identity ok (i:=k-3) (by omega)
  rw [middle] at rival
  have no := (upper_zero (k-3) [1,a,a]).mpr (by simp; omega)
  have full := (lower_zero k (k-3) [2,3]).mpr (by simp; omega)
  rw [no,full] at tgt
  simp only [List.sum_cons, List.sum_nil] at tgt
  have := even_loss k (k-3) v
  have quiet := even_quiet (h:=h) (i:=k-3) (by omega) (by omega)
  have capped : 2*v.sum = 10 + lower k (k-3) v := by omega
  rw [PairedOffsets.count_repeats ok (by omega) pv,
      PairedOffsets.count_repeats budget (by simp) (by simp)] at last
  have len : v.length = 2 := by simp only [List.length_cons,List.length_nil] at last; omega
  clear rival middle last cost ok
  cases v with
  | nil => simp at len
  | cons u t =>
    obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp (by simpa using len)
    simp only [List.sum_cons,List.sum_nil,lower] at capped
    rcases Nat.le_or_ge u w with le | le
    · have : u = 2 := by omega
      subst u
      exact ⟨w,by omega,.refl _,fun _ => rfl⟩
    · have : w = 2 := by omega
      subst w
      exact ⟨u,by omega,.swap _ _ _,fun j => by simp only [lower]; omega⟩

private theorem one (ph : ∀ x ∈ h, 0 < x) (total : h.sum = 1) : h = [1] := by
  cases h with
  | nil => simp at total
  | cons x t =>
    have := ph x (by simp)
    cases t with
    | nil => simp at total; rw [total]
    | cons y u =>
      have := ph y (by simp)
      simp only [List.sum_cons] at total
      omega

/-- Once a raise is still active at a−1, no repeat is clipped there.
The defect of four forces two active raises and one ended unit. -/
private theorem raise_shape (ha : 6 ≤ a) (ph : ∀ x ∈ h, 0 < x)
    (small : h.sum ≤ 2*a+1) (ok : h.sum + v.sum ≤ k)
    (defect : 2*h.sum + lower k (a-1) v = upper (a-1) h + 4)
    (live : upper (a-1) h ≠ 0) : h.Perm [1,a,a] := by
  obtain ⟨x,t,p,ax,wt⟩ := active live
  have sx := p.sum_nat
  rw [List.sum_cons] at sx
  have full := (lower_zero k (a-1) v).mpr (fun _ m => by have := cost_le m; omega)
  have other : upper (a-1) t ≠ 0 := by omega
  obtain ⟨y,u,q,ay,wu⟩ := active other
  have sy := q.sum_nat
  rw [List.sum_cons] at sy
  have stop := (upper_zero (a-1) u).mpr (fun _ m => by have := cost_le m; omega)
  have perm := p.trans (q.cons x)
  have pu : ∀ z ∈ u, 0 < z := fun z m => ph z (perm.symm.subset (by simp [m]))
  have ux := one pu (by omega)
  have xa : x = a := by omega
  have ya : y = a := by omega
  rw [ux,xa,ya] at perm
  exact perm.trans (((List.Perm.swap _ _ []).cons a).trans (.swap _ _ _))

/-- The early reading cannot be explained solely by repeats when
their larger cap is too small. An additional reading at a also
excludes that possibility at every height. -/
private theorem recover (ha : 6 ≤ a) (height : k = 2*a+6+g)
    (cost : h.sum + v.sum = [1,a,a].sum + [2,3].sum)
    (ph : ∀ x ∈ h, 0 < x) (pv : ∀ x ∈ v, 0 < x)
    (first : offset k h v (a-1) = offset k [1,a,a] [2,3] (a-1))
    (middle : offset k h v (k-3) = offset k [1,a,a] [2,3] (k-3))
    (last : offset k h v (k-1) = offset k [1,a,a] [2,3] (k-1))
    (extra : 5+g < a ∨ offset k h v a = offset k [1,a,a] [2,3] a) :
    h.Perm [1,a,a] ∧ v.Perm [2,3] := by
  have total : h.sum + v.sum = 2*a+6 := by simp at cost; omega
  have budget : [1,a,a].sum + [2,3].sum ≤ k := by omega
  have ok : h.sum + v.sum ≤ k := by omega
  obtain ⟨y,hy,perm,correction⟩ := repeats ha (by omega) total pv middle last
  have sy := perm.sum_nat
  simp only [List.sum_cons,List.sum_nil] at sy
  have tgt := offset_identity budget (i:=a-1) (by omega)
  have rival := offset_identity ok (i:=a-1) (by omega)
  rw [first] at rival
  have full := (lower_zero k (a-1) [2,3]).mpr (by simp; omega)
  rw [full] at tgt
  simp only [List.sum_cons,List.sum_nil,upper,ite_eq_left (show a-1 < a by omega),
    ite_eq_right (show ¬ a-1 < 1 by omega)] at tgt
  have defect : 2*h.sum + lower k (a-1) v = upper (a-1) h + 4 := by omega
  have live : upper (a-1) h ≠ 0 := by
    intro stop
    rw [correction] at defect
    simp only [lower] at defect
    rcases extra with gap | more
    · omega
    · have t := offset_identity budget (i:=a) (by omega)
      have r := offset_identity ok (i:=a) (by omega)
      rw [more,correction] at r
      simp only [lower] at r
      simp only [upper,lower,List.sum_cons,List.sum_nil,ite_eq_right (show ¬ a < 1 by omega),
        ite_eq_right (Nat.lt_irrefl a)] at t
      omega
  have shape := raise_shape ha ph (by omega) ok defect live
  have := shape.sum_nat
  simp only [List.sum_cons,List.sum_nil] at this
  have eq : y = 3 := by omega
  exact ⟨shape,eq ▸ perm⟩

theorem three_positions (ha : 6 ≤ a) (height : k = 2*a+6+g) (gap : 5+g < a) :
    Identifies k [1,a,a] [2,3] [a-1,k-3,k-1] := by
  refine ⟨by simp; omega, ?_⟩
  intro h v cost ph pv agree
  exact recover ha height cost ph pv (agree _ (by simp)) (agree _ (by simp))
    (agree _ (by simp)) (.inl gap)

theorem four_positions (ha : 6 ≤ a) (height : k = 2*a+6+g) :
    Identifies k [1,a,a] [2,3] [a-1,a,k-3,k-1] := by
  refine ⟨by simp; omega, ?_⟩
  intro h v cost ph pv agree
  exact recover ha height cost ph pv (agree _ (by simp)) (agree _ (by simp))
    (agree _ (by simp)) (.inr (agree _ (by simp)))

/-- For every even surplus 2a+6 from eighteen onwards the minimum
rises at spare height a−5. -/
theorem threshold (ha : 6 ≤ a) (height : k = 2*a+6+g) :
    Minimum k [1,a,a] [2,3] (if a ≤ 5+g then 4 else 3) := by
  refine ⟨?_, fun _ id => lower_bound ha height id⟩
  split
  · exact ⟨_, four_positions ha height, rfl⟩
  · exact ⟨_, three_positions ha height (by omega), rfl⟩

end PrimeGeometry.Squares.ReadingEven
