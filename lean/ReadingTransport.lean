import ReadingChange
import ReadingRectangle

/-!
# Removing clipping losses from the early readings

A rival with smaller raise cost may have a clipped repeat. At the last
early reading its remaining raise contribution is then zero, whereas
the reference list has a positive even contribution. Remove two active
reference raises. One unit of cost can be returned to an earlier block
without changing any observed weight. This gives a rival of at least
the old raise cost whose repeat contribution needs no clipping.
-/

namespace PrimeGeometry.Squares.ReadingTransport

open ReadingChange

variable {a b i p : Nat} {P H h B xs : List Nat}

private theorem reorder {ys : List Nat} (p : xs.Perm ys) (i : Nat) :
    upper i xs = upper i ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [upper, upper, ih]
  | swap x y l => simp only [upper]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem join (i : Nat) (xs ys : List Nat) :
    upper i (xs ++ ys) = upper i xs + upper i ys := by
  induction xs with
  | nil => simp [upper]
  | cons x xs ih => rw [List.cons_append, upper, upper, ih, Nat.add_assoc]

private theorem full (active : ∀ x ∈ xs, i < x) :
    upper i xs + xs.length = 2*xs.sum ∧ raises i xs = xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at active
    have := ih active.2
    simp only [upper, raises, active.1, ite_true, List.length_cons, List.sum_cons]
    omega

private theorem quiet (stop : upper i xs = 0) : raises i xs = 0 := by
  rw [upper_zero] at stop
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at stop
    rw [raises, ite_eq_right (by omega), ih stop.2, Nat.zero_add]

private def inside (a b x : Nat) := decide (a < x ∧ x ≤ b)
private def block (a b : Nat) (xs : List Nat) := xs.filter (inside a b)
private def rest (a b : Nat) (xs : List Nat) := xs.filter (fun x => !(inside a b x))

private theorem split_block (a b : Nat) (xs : List Nat) :
    (block a b xs ++ rest a b xs).Perm xs := List.filter_append_perm _ _

private theorem within (a b : Nat) (xs : List Nat) :
    ∀ x ∈ block a b xs, a < x ∧ x ≤ b := by
  intro x m
  exact of_decide_eq_true (List.mem_filter.mp m).2

/-- A drop in active count counts the entries of a block. The drop in
odd weight is twice the block sum less its count. -/
private theorem drop (le : a ≤ b) (xs : List Nat) :
    raises a xs = raises b xs + (block a b xs).length ∧
    upper a xs + (block a b xs).length = upper b xs + 2*(block a b xs).sum := by
  unfold block
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    by_cases ax : a < x
    · by_cases bx : b < x
      · have miss : inside a b x = false := by simp [inside, Nat.not_le.mpr bx]
        simp only [List.filter_cons, miss, Bool.false_eq_true, ite_false,
          raises, upper, ax, bx, ite_true]
        omega
      · have hit : inside a b x = true := by simp [inside, ax, Nat.le_of_not_gt bx]
        simp only [List.filter_cons, hit, ite_true, List.sum_cons, List.length_cons,
          raises, upper, ax, bx, ite_false]
        omega
    · have bx : ¬ b < x := by omega
      have miss : inside a b x = false := by simp [inside, ax]
      simp only [List.filter_cons, miss, Bool.false_eq_true, ite_false, raises, upper, ax, bx]
      omega

/-- Moving two additional entries into a block at fixed odd weight costs
one unit. A longer comparison block of no larger weight witnesses room. -/
private theorem room {ys : List Nat} (ab : a < b)
    (tx : ∀ x ∈ xs, a < x ∧ x ≤ b) (ty : ∀ y ∈ ys, a < y ∧ y ≤ b)
    (longer : xs.length < ys.length) {loss : Nat}
    (wt : 2*ys.sum + xs.length + 2*loss = 2*xs.sum + ys.length) :
    ∃ zs : List Nat, zs.length = xs.length + 2 ∧ zs.sum = xs.sum + 1 ∧
      ∀ z ∈ zs, a < z ∧ z ≤ b := by
  have lo := (ReadingRectangle.bounds
    (show ReadingRectangle.Realises ys.length (a+1) b ys.sum ys from ⟨rfl,rfl,ty⟩)).1
  have hi := (ReadingRectangle.bounds
    (show ReadingRectangle.Realises xs.length (a+1) b xs.sum xs from ⟨rfl,rfl,tx⟩)).2
  have gap : xs.length + 2 ≤ ys.length := by omega
  have mul := Nat.mul_le_mul_right a gap
  apply (ReadingRectangle.exists_iff (n:=xs.length+2) (lo:=a+1) (hi:=b) (s:=xs.sum+1)).mpr
  rw [Nat.mul_add, Nat.mul_one] at lo
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul _ _ b]
  omega

/-- At zero the rival has more active raises than the shortened list B.
At p this is no longer true. Take the first crossing and its predecessor
in the observed set, regardless of the order of that set. -/
private theorem adjacent (start : 0 ∈ P) (last : p ∈ P)
    (lt : raises 0 B < raises 0 h) (le : raises p h ≤ raises p B) :
    ∃ a ∈ P, ∃ b ∈ P, a < b ∧ raises a B < raises a h ∧ raises b h ≤ raises b B ∧
      ∀ i ∈ P, i ≤ a ∨ b ≤ i := by
  let right := P.filter (fun i => decide (raises i h ≤ raises i B))
  have nr : right ≠ [] := List.ne_nil_of_mem (show p ∈ right by simp [right,last,le])
  let b := right.min nr
  have rb : b ∈ right := List.min_mem nr
  have bp : b ∈ P ∧ raises b h ≤ raises b B := by simpa [right] using rb
  have pos : 0 < b := Nat.pos_of_ne_zero (by
    intro e
    have := bp.2
    rw [e] at this
    omega)
  let left := P.filter (fun i => decide (i < b))
  have nl : left ≠ [] := List.ne_nil_of_mem (show 0 ∈ left by simp [left,start,pos])
  let a := left.max nl
  have la : a ∈ left := List.max_mem nl
  have ap : a ∈ P ∧ a < b := by simpa [left] using la
  refine ⟨a,ap.1,b,bp.1,ap.2,?_,bp.2,?_⟩
  · apply Nat.lt_of_not_ge
    intro e
    have mem : a ∈ right := by simp [right,ap.1,e]
    have : b ≤ a := List.min_le_of_mem mem
    omega
  · intro i m
    by_cases ib : i < b
    · exact Or.inl (List.le_max_of_mem (show i ∈ left by simp [left,m,ib]))
    · exact Or.inr (Nat.le_of_not_gt ib)

/-- Replace only the entries from one open-closed interval. -/
private theorem replace_block {zs : List Nat} (pos : Pos B)
    (gap : ∀ i ∈ P, i ≤ a ∨ b ≤ i)
    (len : zs.length = (block a b B).length + 2)
    (sum : zs.sum = (block a b B).sum + 1)
    (ok : ∀ z ∈ zs, a < z ∧ z ≤ b) :
    ∃ t : List Nat, Pos t ∧ t.sum = B.sum + 1 ∧ ∀ i ∈ P, upper i t = upper i B := by
  have perm := split_block a b B
  refine ⟨zs ++ rest a b B, ?_, ?_, ?_⟩
  · intro x m
    rcases List.mem_append.mp m with l | r
    · have := ok x l
      omega
    · exact pos x (List.mem_filter.mp r).1
  · rw [← perm.sum_nat, List.sum_append, List.sum_append, sum]
    omega
  · intro i m
    rw [← reorder perm, join, join]
    have small := within a b B
    rcases gap i m with l | r
    · have := full (i:=i) (xs:=zs) (fun z mz => by have := ok z mz; omega)
      have := full (i:=i) (xs:=block a b B) (fun x mx => by have := small x mx; omega)
      omega
    · have z := (upper_zero i zs).mpr (fun x mx => by have := ok x mx; omega)
      have w := (upper_zero i (block a b B)).mpr (fun x mx => by have := small x mx; omega)
      rw [z,w]

/-- Recover one unit in the prefix, using the count crossing if position
zero is present. Otherwise an extra unit raise is invisible. -/
private theorem refund (ok : Pos B) (last : p ∈ P) (stop : upper p h = 0)
    (start : 0 ∈ P → raises 0 B < raises 0 h)
    (compare : ∀ a ∈ P, ∀ b ∈ P, a ≤ b →
      ∃ l : Nat, upper a h + upper b B + 2*l = upper a B + upper b h) :
    ∃ t : List Nat, Pos t ∧ t.sum = B.sum + 1 ∧ ∀ i ∈ P, upper i t = upper i B := by
  by_cases first : 0 ∈ P
  · obtain ⟨a,ma,b,mb,ab,x,y,gap⟩ := adjacent first last (start first) (by
      rw [quiet stop]
      exact Nat.zero_le _)
    have lo := Nat.le_of_lt ab
    have dh := drop lo h
    have dB := drop lo B
    obtain ⟨l,eq⟩ := compare a ma b mb lo
    obtain ⟨zs,len,sum,okz⟩ := room ab (within a b B) (within a b h)
      (by omega) (loss:=l) (by omega)
    exact replace_block ok gap len sum okz
  · refine ⟨1::B, ?_, ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨by decide, ok⟩
    · rw [List.sum_cons, Nat.add_comm]
    · intro i m
      have : i ≠ 0 := fun e => first (e ▸ m)
      rw [upper, ite_eq_right (by omega), Nat.zero_add]

private theorem active (nz : 0 < upper p H) : ∃ a ∈ H, p < a := by
  apply Classical.byContradiction
  intro fail
  have := (upper_zero p H).mpr fun x m => Nat.le_of_not_gt fun g => fail ⟨x,m,g⟩
  omega

/-- A positive even remaining weight cannot come from a single raise.
The two selected raises contribute the same weight at all earlier cuts. -/
private theorem remove_two (ok : Pos H) (nz : 0 < upper p H)
    (even : upper p H % 2 = 0) :
    ∃ (x y : Nat) (B : List Nat), H.Perm (x :: y :: B) ∧ p < x ∧ p < y ∧
      Pos B ∧ H.length = B.length + 2 ∧ B.sum + 1 < H.sum ∧
      ∀ i ≤ p, upper i H + 2*(B.sum+1) = upper i B + 2*H.sum := by
  obtain ⟨x,mx,px⟩ := active nz
  have e := List.perm_cons_erase mx
  have ux := reorder e p
  rw [upper, ite_eq_left px] at ux
  obtain ⟨y,my,py⟩ := active (p:=p) (H:=H.erase x) (by omega)
  have perm := e.trans ((List.perm_cons_erase my).cons x)
  have sum := perm.sum_nat
  have len := perm.length_eq
  simp only [List.length_cons, List.sum_cons] at len sum
  refine ⟨x,y,(H.erase x).erase y,perm,px,py,?_,by omega,by omega,?_⟩
  · exact fun i m => ok i (List.mem_of_mem_erase (List.mem_of_mem_erase m))
  · intro i le
    rw [reorder perm, upper, upper, ite_eq_left (show i < x by omega),
      ite_eq_left (show i < y by omega)]
    omega

/-- A matching rival can be replaced by one with zero clipping loss
and no greater transfer of cost from raises into repeats. -/
theorem strip : ReadingChange.Strip := by
  intro H P h f posH posh early smaller zero mono clipped agree
  by_cases ne : P = []
  · exact ⟨h,posh,Nat.le_refl _,smaller,by simp [Lossless,ne]⟩
  let p := P.max ne
  have last : p ∈ P := List.max_mem ne
  have le : ∀ i ∈ P, i ≤ p := fun _ m => List.le_max_of_mem m
  by_cases loss : 0 < f p
  · have stop := clipped p last loss
    have endEq := agree p last
    have nz : 0 < upper p H := Nat.pos_of_ne_zero (by
      intro quiet
      obtain ⟨a,m,lt⟩ := early p last
      exact Nat.not_le.mpr lt ((upper_zero p H).mp quiet a m))
    obtain ⟨_,_,B,_,_,_,ok,len,small,eq⟩ := remove_two posH nz (by omega)
    have start : 0 ∈ P → raises 0 B < raises 0 h := by
      intro first
      have := agree 0 first
      have := full posh
      have := full posH
      have := full ok
      omega
    have compare : ∀ a ∈ P, ∀ b ∈ P, a ≤ b →
        ∃ l : Nat, upper a h + upper b B + 2*l = upper a B + upper b h := by
      intro a ma b mb ab
      have := agree a ma
      have := agree b mb
      have := eq a (le a ma)
      have := eq b (le b mb)
      have := mono a ma b mb ab
      exact ⟨f b - f a, by omega⟩
    obtain ⟨t,post,sum,same⟩ := refund ok last stop start compare
    have := eq p (Nat.le_refl _)
    refine ⟨t,post,by omega,by omega,?_⟩
    intro i m
    rw [same i m, sum]
    have := eq i (le i m)
    omega
  · refine ⟨h,posh,Nat.le_refl _,smaller,?_⟩
    intro i m
    have := mono i m p last (le i m)
    have := agree i m
    omega

/-- Any raise active through all the tests can absorb every unit of
the saving except one. Its contribution grows by twice the cost added. -/
private theorem grow_active {t : List Nat} (pt : Pos t) (save : t.sum < H.sum)
    (same : Lossless H P t) (last : ∀ i ∈ P, i ≤ p) (live : 0 < upper p t) :
    ∃ u : List Nat, Pos u ∧ u.sum + 1 = H.sum ∧ Lossless H P u := by
  obtain ⟨x,m,lt⟩ := active live
  have perm := List.perm_cons_erase m
  have sum := perm.sum_nat
  rw [List.sum_cons] at sum
  let y := x + (H.sum - t.sum - 1)
  have xy : x ≤ y := Nat.le_add_right _ _
  refine ⟨y :: t.erase x, ?_, ?_, ?_⟩
  · exact List.forall_mem_cons.mpr ⟨by omega, fun _ mi => pt _ (List.mem_of_mem_erase mi)⟩
  · rw [List.sum_cons]
    unfold y
    omega
  · intro i mi
    have eq := same i mi
    have := last i mi
    rw [reorder perm, upper, ite_eq_left (show i < x by omega)] at eq
    rw [upper, ite_eq_left (show i < y by omega), List.sum_cons]
    unfold y
    omega

/-- Either some matching rival transfers just one unit of raise cost,
or the last test is immediately before exactly two maximum raises end
and the given rival transfers precisely their common odd weight. -/
theorem one_or_two {t : List Nat} (ph : Pos H) (pt : Pos t) (save : t.sum < H.sum)
    (same : Lossless H P t) (active : ∀ i ∈ P, ∃ a ∈ H, i < a) (top : Top b H) :
    (∃ u : List Nat, Pos u ∧ u.sum + 1 = H.sum ∧ Lossless H P u) ∨
    (b-1 ∈ P ∧ H.count b = 2 ∧ t.sum + (2*b-1) = H.sum) := by
  by_cases empty : P = []
  · left
    refine ⟨List.replicate (H.sum-1) 1, ?_, ?_, by simp [Lossless,empty]⟩
    · intro x m
      have := (List.mem_replicate.mp m).2
      omega
    · rw [List.sum_replicate_nat, Nat.mul_one]
      omega
  have last : ∀ i ∈ P, i ≤ b-1 := by
    intro i m
    obtain ⟨a,ma,ia⟩ := active i m
    have := top.2 a ma
    omega
  by_cases atEnd : b-1 ∈ P
  · by_cases stop : upper (b-1) t = 0
    · have endEq := same (b-1) atEnd
      obtain ⟨x,y,B,perm,px,py,ok,len,small,eq⟩ :=
        remove_two (p:=b-1) ph (by omega) (by omega)
      have ex : x = b := by
        have := top.2 x (perm.symm.subset (by simp))
        omega
      have ey : y = b := by
        have := top.2 y (perm.symm.subset (by simp))
        omega
      subst x y
      by_cases more : b ∈ B
      · have start : 0 ∈ P → raises 0 B < raises 0 t := by
          intro first
          have := same 0 first
          have := full pt
          have := full ph
          have := full ok
          omega
        have compare : ∀ i ∈ P, ∀ j ∈ P, i ≤ j →
            ∃ l : Nat, upper i t + upper j B + 2*l = upper i B + upper j t := by
          intro i mi j mj _
          have := same i mi
          have := same j mj
          have := eq i (last i mi)
          have := eq j (last j mj)
          exact ⟨0, by omega⟩
        obtain ⟨u,pu,sum,weights⟩ := refund ok atEnd stop start compare
        have matchU : Lossless H P u := by
          intro i m
          rw [weights i m, sum, Nat.add_comm (2*H.sum)]
          exact (eq i (last i m)).symm
        have live : 0 < upper (b-1) u := by
          rw [weights _ atEnd]
          apply Nat.pos_of_ne_zero
          intro no
          have := (upper_zero (b-1) B).mp no b more
          omega
        exact .inl (grow_active pu (by omega) matchU last live)
      · have z := (upper_zero (b-1) B).mpr (by
          intro x m
          have := top.2 x (perm.symm.subset (by simp [m]))
          have : x ≠ b := fun e => more (e ▸ m)
          omega)
        have wt := reorder perm (b-1)
        simp only [upper, ite_eq_left px, z] at wt
        refine .inr ⟨atEnd, ?_, by omega⟩
        rw [perm.count_eq]
        simp [List.count_eq_zero_of_not_mem more]
    · exact .inl (grow_active pt save same last (Nat.pos_of_ne_zero stop))
  · have gap : ∀ i ∈ P, i < b-1 := by
      intro i m
      have := last i m
      have : i ≠ b-1 := fun e => atEnd (e ▸ m)
      omega
    have positive := gap _ (List.max_mem empty)
    have perm := List.perm_cons_erase top.1
    have sum := perm.sum_nat
    rw [List.sum_cons] at sum
    refine .inl ⟨(b-1)::H.erase b, ?_, ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨by omega, fun _ m => ph _ (List.mem_of_mem_erase m)⟩
    · rw [List.sum_cons]
      omega
    · intro i m
      have := gap i m
      rw [reorder perm, upper, upper, ite_eq_left (show i < b by omega),
        ite_eq_left (show i < b-1 by omega), List.sum_cons]
      omega

end PrimeGeometry.Squares.ReadingTransport
