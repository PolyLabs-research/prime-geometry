import ReadingSharp

/-!
# Repeat windows forced by identifying readings

Write j = k-i for the cap of offset position i. A gap in the repeat
support, a forced single cap, or a pair of adjacent isolated singletons
gives a closed interval of caps. Every identifying list must hit each
interval, even if the raises are not known. Distinct intervals are
disjoint. With the raises fixed and the repeat total known, hitting
all windows is also sufficient. The support includes a sentinel at zero.
-/

namespace PrimeGeometry.Squares.ReadingWindows

open ReadingSharp

variable {k : Nat} {H V xs : List Nat}

def Support (V : List Nat) (x : Nat) : Prop := x = 0 ∨ x ∈ V

/-- The whole open gap between two consecutive supported sizes. -/
def Gap (V : List Nat) (p q : Nat) : Prop :=
  0 < p ∧ p ≤ q ∧ Support V (p-1) ∧ q+1 ∈ V ∧
    ∀ d ∈ V, d < p ∨ q < d

/-- A repeated size, or a size between two immediate neighbours. -/
def Forced (V : List Nat) (d : Nat) : Prop :=
  d ∈ V ∧ (2 ≤ V.count d ∨ (Support V (d-1) ∧ d+1 ∈ V))

/-- A whole run of two positive sizes, each occurring once. -/
def Twins (V : List Nat) (d : Nat) : Prop :=
  d ∈ V ∧ d+1 ∈ V ∧ V.count d = 1 ∧ V.count (d+1) = 1 ∧
    ¬ Support V (d-1) ∧ d+2 ∉ V

/-- Both endpoints of a window belong to it. -/
def Window (V : List Nat) (w : Nat × Nat) : Prop :=
  Gap V w.1 w.2 ∨ (w.2 = w.1 ∧ Forced V w.1) ∨ (w.2 = w.1+1 ∧ Twins V w.1)

def Contains (w : Nat × Nat) (j : Nat) : Prop := w.1 ≤ j ∧ j ≤ w.2

/-- The sampled caps meet every repeat window. -/
def Covers (k : Nat) (V xs : List Nat) : Prop :=
  ∀ w, Window V w → ∃ i ∈ xs, Contains w (k-i)

/-- Identification against rivals with fixed raises and fixed repeat total. -/
def Recovers (k : Nat) (H V xs : List Nat) : Prop :=
  (∀ i ∈ xs, i ≤ k) ∧
  ∀ v : List Nat, v.sum = V.sum → (∀ x ∈ v, 0 < x) →
    (∀ i ∈ xs, offset k H v i = offset k H V i) → v.Perm V

theorem restrict (ph : ∀ z ∈ H, 0 < z) (id : Identifies k H V xs) :
    Recovers k H V xs :=
  ⟨id.1, fun v cost pos eq => (id.2 H v (by rw [cost]) ph pos eq).2⟩

private theorem lower_perm {v w : List Nat} (p : v.Perm w) (k i : Nat) :
    lower k i v = lower k i w := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [lower, lower, ih]
  | swap x y l => simp only [lower]; omega
  | trans _ _ ih jh => exact ih.trans jh

/-- It suffices to use rivals that change only the repeat list. -/
private theorem changed {v w : List Nat}
    (fit : H.sum + V.sum ≤ k) (id : Recovers k H V xs)
    (perm : V.Perm v) (sum : w.sum = v.sum) (pw : ∀ x ∈ w, 0 < x)
    (diff : ¬ w.Perm v) (P : Nat → Prop)
    (same : ∀ i, i ≤ k → ¬ P (k-i) → lower k i w = lower k i v) :
    ∃ i ∈ xs, P (k-i) := by
  apply Classical.byContradiction
  intro miss
  have cost := perm.sum_nat
  apply diff
  refine (id.2 w (by omega) pw ?_).trans perm
  intro i hi
  have valid := id.1 i hi
  have a := offset_identity fit valid
  have b := offset_identity (k := k) (h := H) (v := w) (by omega) valid
  rw [lower_perm perm] at a
  rw [same i valid (fun m => miss ⟨i,hi,m⟩)] at b
  omega

/-- Moving a unit inwards forces a reading strictly between the sizes.
    For x = 0 the rival splits y into 1 and y-1. -/
theorem open_interval {x y : Nat} (hx : Support V x) (hy : y ∈ V) (gap : x+2 ≤ y)
    (pv : ∀ z ∈ V, 0 < z)
    (fit : H.sum + V.sum ≤ k) (id : Recovers k H V xs) :
    ∃ i ∈ xs, x < k-i ∧ k-i < y := by
  rcases hx with rfl | mem
  · have p := List.perm_cons_erase hy
    apply changed (w := 1 :: (y-1) :: V.erase y) fit id p _ _ _ (fun j => 0 < j ∧ j < y)
    · intro i hi miss
      simp only [lower]
      omega
    · simp only [List.sum_cons]
      omega
    · simp only [List.forall_mem_cons]
      exact ⟨by decide, by omega, fun z hz => pv _ (p.symm.subset (List.mem_cons_of_mem _ hz))⟩
    · intro same
      have := same.length_eq
      simp at this
  · have ym : y ∈ V.erase x := (List.mem_erase_of_ne (by omega)).mpr hy
    let t := (V.erase x).erase y
    have p : V.Perm (x :: y :: t) :=
      (List.perm_cons_erase mem).trans ((List.perm_cons_erase ym).cons x)
    apply changed (w := (x+1)::(y-1)::t) fit id p _ _ _ (fun j => x < j ∧ j < y)
    · intro i hi miss
      simp only [lower]
      omega
    · simp only [List.sum_cons]
      omega
    · simp only [List.forall_mem_cons]
      exact ⟨by omega,by omega,fun z hz => pv _ (p.symm.subset (by simp [hz]))⟩
    · intro same
      have eq := same.count_eq x
      simp [show y-1 ≠ x by omega,show y ≠ x by omega] at eq <;> omega

/-- Moving a unit outwards forces a reading in the closed interval.
    The two chosen occurrences may have the same size. If x = 1
    the zero left by the transfer is simply deleted. -/
theorem closed_interval {x y : Nat}
    (hx : x ∈ V) (hy : y ∈ V.erase x) (le : x ≤ y)
    (pv : ∀ z ∈ V, 0 < z)
    (fit : H.sum + V.sum ≤ k) (id : Recovers k H V xs) :
    ∃ i ∈ xs, x ≤ k-i ∧ k-i ≤ y := by
  let t := (V.erase x).erase y
  have p : V.Perm (x :: y :: t) :=
    (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy).cons x)
  have pt : ∀ z ∈ t, 0 < z :=
    fun z hz => pv _ (p.symm.subset (by simp [hz]))
  have pos := pv x hx
  by_cases unit : x = 1
  · subst x
    apply changed (w := (y+1)::t) fit id p _ _ _ (fun j => 1 ≤ j ∧ j ≤ y)
    · intro i hi miss
      simp only [lower]
      omega
    · simp only [List.sum_cons]
      omega
    · exact List.forall_mem_cons.mpr ⟨by omega, pt⟩
    · intro same
      have := same.length_eq
      simp at this
  · apply changed (w := (x-1)::(y+1)::t) fit id p _ _ _ (fun j => x ≤ j ∧ j ≤ y)
    · intro i hi miss
      simp only [lower]
      omega
    · simp only [List.sum_cons]
      omega
    · simp only [List.forall_mem_cons]
      exact ⟨by omega, by omega, pt⟩
    · intro same
      have eq := same.count_eq (x-1)
      simp [show x ≠ x-1 by omega, show y ≠ x-1 by omega,
        show y+1 ≠ x-1 by omega] at eq <;> omega

/-- Each of the three kinds of interval needs at least one cap. -/
theorem hit_fixed {w : Nat × Nat} (win : Window V w)
    (pv : ∀ z ∈ V, 0 < z)
    (fit : H.sum + V.sum ≤ k) (id : Recovers k H V xs) :
    ∃ i ∈ xs, Contains w (k-i) := by
  rcases win with ⟨hp,le,left,right,_⟩ | ⟨eq,mem,many | ⟨left,right⟩⟩ | ⟨eq,mem,next,_⟩
  · obtain ⟨i,hi,lo,up⟩ := open_interval left right (by omega) pv fit id
    exact ⟨i,hi,by unfold Contains; omega⟩
  · have again : w.1 ∈ V.erase w.1 := by
      rw [← List.count_pos_iff, List.count_erase_self]
      omega
    obtain ⟨i,hi,lo,up⟩ := closed_interval mem again (by omega) pv fit id
    exact ⟨i,hi,by unfold Contains; omega⟩
  · have pos := pv _ mem
    obtain ⟨i,hi,lo,up⟩ := open_interval left right (by omega) pv fit id
    exact ⟨i,hi,by unfold Contains; omega⟩
  · have other : w.1+1 ∈ V.erase w.1 := (List.mem_erase_of_ne (by omega)).mpr next
    obtain ⟨i,hi,lo,up⟩ := closed_interval mem other (by omega) pv fit id
    exact ⟨i,hi,by unfold Contains; omega⟩


/-- Full identification forces every repeat window to be hit. -/
theorem hit {w : Nat × Nat} (win : Window V w)
    (ph : ∀ z ∈ H, 0 < z) (pv : ∀ z ∈ V, 0 < z)
    (fit : H.sum + V.sum ≤ k) (id : Identifies k H V xs) :
    ∃ i ∈ xs, Contains w (k-i) :=
  hit_fixed win pv fit (restrict ph id)

private theorem same_gap {p q r s j : Nat} (a : Gap V p q) (b : Gap V r s)
    (hj : p ≤ j ∧ j ≤ q) (hj' : r ≤ j ∧ j ≤ s) : p = r ∧ q = s := by
  obtain ⟨hp,_,left,right,empty⟩ := a
  obtain ⟨hr,_,start,stop,no⟩ := b
  have one := empty _ stop
  have two := no _ right
  rcases left with eq | mem
  · rcases start with sr | ms
    · omega
    · have := empty _ ms
      omega
  · have := no _ mem
    rcases start with sr | ms
    · omega
    · have := empty _ ms
      omega

private theorem twin_mem {d j : Nat} (tw : Twins V d) (lo : d ≤ j) (hi : j ≤ d+1) :
    j ∈ V ∧ ¬ Forced V j := by
  obtain ⟨mem,next,once,twice,left,right⟩ := tw
  rcases (show j = d ∨ j = d+1 by omega) with rfl | rfl
  · exact ⟨mem,fun e => e.2.elim (by omega) (fun h => left h.1)⟩
  · exact ⟨next,fun e => e.2.elim (by omega) (fun h => right h.2)⟩

/-- Any two windows containing the same cap must be identical. -/
theorem disjoint {w u : Nat × Nat} {j : Nat} (a : Window V w) (b : Window V u)
    (hj : Contains w j) (hj' : Contains u j) : w = u := by
  obtain ⟨wp,wq⟩ := hj
  obtain ⟨up,uq⟩ := hj'
  rcases a with ga | ⟨ew,fw⟩ | ⟨ew,tw⟩ <;>
    rcases b with gb | ⟨eu,fu⟩ | ⟨eu,tu⟩
  · have eq := same_gap ga gb ⟨wp,wq⟩ ⟨up,uq⟩
    exact Prod.ext eq.1 eq.2
  · have := ga.2.2.2.2 _ fu.1
    omega
  · have := ga.2.2.2.2 _ (twin_mem tu up (by omega)).1
    omega
  · have := gb.2.2.2.2 _ fw.1
    omega
  · exact Prod.ext (by omega) (by omega)
  · have no := (twin_mem tu up (by omega)).2
    rw [show j = w.1 by omega] at no
    exact (no fw).elim
  · have := gb.2.2.2.2 _ (twin_mem tw wp (by omega)).1
    omega
  · have no := (twin_mem tw wp (by omega)).2
    rw [show j = u.1 by omega] at no
    exact (no fu).elim
  · have e : w.1 = u.1 := by
      rcases (show w.1 = u.1 ∨ w.1 + 1 = u.1 ∨ u.1 + 1 = w.1 by omega) with h | h | h
      · exact h
      · have m := tu.2.1
        rw [← h] at m
        exact (tw.2.2.2.2.2 m).elim
      · have m := tw.2.1
        rw [← h] at m
        exact (tu.2.2.2.2.2 m).elim
    exact Prod.ext e (by omega)

/-- Extract one distinct reading per window in any duplicate-free family. -/
theorem select {ws : List (Nat × Nat)}
    (wins : ∀ w ∈ ws, Window V w) (distinct : ws.Nodup)
    (cover : Covers k V xs) :
    ∃ ys : List Nat, ys ⊆ xs ∧ ys.Nodup ∧ ys.length = ws.length ∧
      ∀ i ∈ ys, ∃ w ∈ ws, Contains w (k-i) := by
  induction ws with
  | nil => exact ⟨[], by simp⟩
  | cons w ws ih =>
    rw [List.forall_mem_cons] at wins
    rw [List.nodup_cons] at distinct
    obtain ⟨i,mi,hi⟩ := cover w wins.1
    obtain ⟨ys,sub,nd,len,inside⟩ := ih wins.2 distinct.2
    refine ⟨i :: ys, List.cons_subset.mpr ⟨mi,sub⟩, List.nodup_cons.mpr ⟨?_,nd⟩,
      by simp [len], ?_⟩
    · intro mem
      obtain ⟨u,mu,hu⟩ := inside i mem
      exact distinct.1 ((disjoint wins.1 (wins.2 _ mu) hi hu).symm ▸ mu)
    · intro j mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact ⟨w,List.mem_cons_self,hi⟩
      · obtain ⟨u,mu,hu⟩ := inside j m
        exact ⟨u,List.mem_cons_of_mem _ mu,hu⟩


/-- Largest supported size below a positive repeat, or the sentinel. -/
private def previous (V : List Nat) (y : Nat) : Nat :=
  (0 :: V.filter (fun x => x < y)).max (by simp)

private theorem previous_gap {p q : Nat} (gap : Gap V p q) :
    previous V (q+1) + 1 = p := by
  let l := 0 :: V.filter (fun x => x < q+1)
  have ne : l ≠ [] := by simp [l]
  have pos := gap.1
  have right := gap.2.1
  have exists_left : p-1 ∈ l := by
    rcases gap.2.2.1 with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨h, by simp; omega⟩))
  have lo : p-1 ≤ l.max ne := List.le_max_of_mem exists_left
  have hi : l.max ne < p := by
    rcases List.mem_cons.mp (List.max_mem ne) with eq | mem
    · omega
    · obtain ⟨m,le⟩ := List.mem_filter.mp mem
      have := gap.2.2.2.2 _ m
      simp only [decide_eq_true_eq] at le
      omega
  change l.max ne + 1 = p
  omega

private def candidates (V : List Nat) :=
  V.flatMap (fun d => [(previous V d + 1, d-1), (d,d), (d,d+1)])

private theorem candidate {w : Nat × Nat} (win : Window V w) : w ∈ candidates V := by
  rw [candidates,List.mem_flatMap]
  rcases win with gap | ⟨eq,mem,_⟩ | ⟨eq,mem,_⟩
  · refine ⟨_, gap.2.2.2.1, List.mem_cons.mpr (Or.inl ?_)⟩
    exact Prod.ext (previous_gap gap).symm (by simp)
  · exact ⟨_,mem,List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl (Prod.ext rfl eq)))⟩
  · exact ⟨_,mem,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons.mpr (Or.inl (Prod.ext rfl eq))))⟩

private def windowDec (V : List Nat) (w : Nat × Nat) : Decidable (Window V w) := by
  unfold Window Gap Forced Twins Support
  infer_instance

private def keep (V : List Nat) (w : Nat × Nat) : Bool := @decide _ (windowDec V w)

private theorem check {w : Nat × Nat} : keep V w = true ↔ Window V w :=
  @decide_eq_true_iff _ (windowDec V w)

private def unique : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | w :: ws => let us := unique ws; if w ∈ us then us else w :: us

private theorem mem_unique (w : Nat × Nat) (ws : List (Nat × Nat)) :
    w ∈ unique ws ↔ w ∈ ws := by
  induction ws with
  | nil => simp [unique]
  | cons u us ih =>
    simp only [unique]
    split
    · rename_i mem
      rw [List.mem_cons,← ih]
      exact ⟨Or.inr,fun e => e.elim (fun eq => eq.symm ▸ mem) id⟩
    · simp only [List.mem_cons,ih]

private theorem unique_nodup (ws : List (Nat × Nat)) : (unique ws).Nodup := by
  induction ws with
  | nil => simp [unique]
  | cons u us ih =>
    simp only [unique]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

/-- Compute the distinct windows using the repeat list alone. -/
def windows (V : List Nat) := unique ((candidates V).filter (keep V))

theorem mem_windows {w : Nat × Nat} : w ∈ windows V ↔ Window V w := by
  rw [windows,mem_unique,List.mem_filter,check]
  exact ⟨And.right,fun h => ⟨candidate h,h⟩⟩

theorem nodup_windows (V : List Nat) : (windows V).Nodup := unique_nodup _

theorem count_le (cover : Covers k V xs) :
    (windows V).length ≤ xs.length := by
  obtain ⟨ys,sub,nd,len,_⟩ :=
    select (fun _ m => mem_windows.mp m) (nodup_windows V) cover
  rw [← len]
  exact nd.length_le_of_subset sub

/-- Every identifying list has at least one separate reading per window. -/
theorem necessary (ph : ∀ z ∈ H, 0 < z) (pv : ∀ z ∈ V, 0 < z)
    (fit : H.sum + V.sum ≤ k) (id : Identifies k H V xs) :
    (windows V).length ≤ xs.length :=
  count_le (k := k) (fun _ win => hit win ph pv fit id)


/-! ## Recovering the repeats when both totals are known -/

/-- Every possible inward transfer contains one of the listed windows. -/
private theorem inside_open {x y : Nat}
    (hx : Support V x) (hy : y ∈ V) (space : x+2 ≤ y) :
    ∃ w, Window V w ∧ x < w.1 ∧ w.2 < y := by
  by_cases mid : ∃ z ∈ V, x < z ∧ z < y
  · obtain ⟨z,mz,xz,zy⟩ := mid
    by_cases left : x+2 ≤ z
    · obtain ⟨w,win,lo,hi⟩ := inside_open hx mz left
      exact ⟨w,win,lo,by omega⟩
    by_cases right : z+2 ≤ y
    · obtain ⟨w,win,lo,hi⟩ := inside_open (Or.inr mz) hy right
      exact ⟨w,win,by omega,hi⟩
    have must : Forced V z := by
      exact ⟨mz,Or.inr ⟨by rw [show z-1 = x by omega]; exact hx,
        by rw [show z+1 = y by omega]; exact hy⟩⟩
    exact ⟨(z,z),Or.inr (Or.inl ⟨rfl,must⟩),xz,zy⟩
  · have gap : Gap V (x+1) (y-1) := by
      refine ⟨by omega, by omega, by simpa using hx,
        by rw [show y-1+1 = y by omega]; exact hy, ?_⟩
      intro d md
      have absent : ¬ (x < d ∧ d < y) := fun h => mid ⟨d,md,h⟩
      omega
    exact ⟨(x+1,y-1),Or.inl gap,by simp,by simp; omega⟩
termination_by y-x
decreasing_by all_goals omega

/-- Every outward transfer contains a listed window too. -/
private theorem inside_closed {x y : Nat} (hx : x ∈ V) (hy : y ∈ V.erase x) (le : x ≤ y) :
    ∃ w, Window V w ∧ x ≤ w.1 ∧ w.2 ≤ y := by
  have ym := List.mem_of_mem_erase hy
  by_cases big : x+2 ≤ y
  · obtain ⟨w,win,lo,hi⟩ := inside_open (Or.inr hx) ym big
    exact ⟨w,win,by omega,by omega⟩
  by_cases fx : Forced V x
  · exact ⟨(x,x),Or.inr (Or.inl ⟨rfl,fx⟩),Nat.le_refl _,le⟩
  by_cases fy : Forced V y
  · exact ⟨(y,y),Or.inr (Or.inl ⟨rfl,fy⟩),le,Nat.le_refl _⟩
  have cx : V.count x = 1 := by
    have pos := List.count_pos_iff.mpr hx
    have no : ¬ 2 ≤ V.count x := fun h => fx ⟨hx,Or.inl h⟩
    omega
  have cy : V.count y = 1 := by
    have pos := List.count_pos_iff.mpr ym
    have no : ¬ 2 ≤ V.count y := fun h => fy ⟨ym,Or.inl h⟩
    omega
  have ne : x ≠ y := by
    intro eq
    subst y
    rw [← List.count_pos_iff,List.count_erase_self] at hy
    omega
  have eq : y = x+1 := by omega
  subst y
  have pair : Twins V x := by
    refine ⟨hx,ym,cx,cy,?_,?_⟩
    · exact fun near => fx ⟨hx,Or.inr ⟨near,ym⟩⟩
    · exact fun near => fy ⟨ym,Or.inr ⟨Or.inr (by simpa using hx),near⟩⟩
  exact ⟨(x,x+1),Or.inr (Or.inr ⟨rfl,pair⟩),Nat.le_refl _,Nat.le_refl _⟩

/-- Total repeat contribution at cap j, with the factor of two removed. -/
def capped (j : Nat) (V : List Nat) := (V.map (fun d => min j d)).sum

private def slope (j : Nat) (V : List Nat) := (V.filter (fun d => j < d)).length

private theorem step (V : List Nat) (j : Nat) :
    capped (j+1) V = capped j V + slope j V := by
  unfold capped slope
  induction V with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : j < x
    · simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq,
        ite_eq_left h,List.length_cons]
      omega
    · simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq,
        ite_eq_right h]
      omega

private theorem ends (V : List Nat) :
    capped 0 V = 0 ∧ ∀ j, V.sum ≤ j → capped j V = V.sum := by
  unfold capped
  induction V with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    refine ⟨by omega, ?_⟩
    intro j hj
    have := ih.2 j (by omega)
    omega

private theorem slope_le (V : List Nat) {a b : Nat} (h : a ≤ b) :
    slope b V ≤ slope a V := by
  unfold slope
  induction V with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

private theorem slope_drop (V : List Nat) (j : Nat) :
    slope j V = slope (j+1) V + V.count (j+1) := by
  unfold slope
  induction V with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons,decide_eq_true_eq,List.count_cons,beq_iff_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

private theorem lost {a b : Nat} (h : slope b V < slope a V) :
    ∃ x ∈ V, a < x ∧ x ≤ b := by
  unfold slope at h
  induction V with
  | nil => simp at h
  | cons x xs ih =>
    by_cases crossed : a < x ∧ x ≤ b
    · exact ⟨x,List.mem_cons_self,crossed⟩
    have h' : (xs.filter (fun d => b < d)).length < (xs.filter (fun d => a < d)).length := by
      simp only [List.filter_cons,decide_eq_true_eq] at h
      split at h <;> split at h <;> (try simp only [List.length_cons] at h) <;> omega
    obtain ⟨y,hy,m⟩ := ih h'
    exact ⟨y,List.mem_cons_of_mem _ hy,m⟩


private theorem drop_window {a b : Nat} (h : slope b V + 2 ≤ slope a V) :
    ∃ w, Window V w ∧ a < w.1 ∧ w.2 ≤ b := by
  obtain ⟨x,hx,ax,xb⟩ := lost (V := V) (a := a) (b := b) (by omega)
  have split (j : Nat) : slope j V = slope j (x :: V.erase x) :=
    ((List.perm_cons_erase hx).filter _).length_eq
  have other : slope b (V.erase x) < slope a (V.erase x) := by
    rw [split a, split b] at h
    unfold slope at *
    simp only [List.filter_cons,decide_eq_true_eq,ite_eq_left ax,
      ite_eq_right (show ¬ b < x by omega),List.length_cons] at h
    omega
  obtain ⟨y,hy,ay,yb⟩ := lost other
  by_cases le : x ≤ y
  · obtain ⟨w,win,lo,hi⟩ := inside_closed hx hy le
    exact ⟨w,win,by omega,by omega⟩
  · have m : x ∈ V.erase y := (List.mem_erase_of_ne (by omega)).mpr hx
    obtain ⟨w,win,lo,hi⟩ := inside_closed (List.mem_of_mem_erase hy) m (by omega)
    exact ⟨w,win,by omega,by omega⟩

/-- Extend one strict inequality to a maximal interval of strict inequalities. -/
private theorem segment {P : Nat → Prop} {j T : Nat}
    (start : ¬ P 0) (stop : ¬ P T) (yes : P j) (le : j ≤ T) :
    ∃ a b, a+2 ≤ b ∧ ¬ P a ∧ ¬ P b ∧ ∀ i, a < i → i < b → P i := by
  classical
  let l := (List.range (j+1)).filter (fun x => decide (¬ P x))
  let r := (List.range (T+1)).filter (fun x => decide (j ≤ x ∧ ¬ P x))
  have left (x : Nat) : x ∈ l ↔ x ≤ j ∧ ¬ P x := by simp [l,Nat.lt_succ_iff]
  have right (x : Nat) : x ∈ r ↔ x ≤ T ∧ j ≤ x ∧ ¬ P x := by simp [r,Nat.lt_succ_iff]
  have ln : l ≠ [] := List.ne_nil_of_mem ((left 0).mpr ⟨Nat.zero_le _,start⟩)
  have rn : r ≠ [] := List.ne_nil_of_mem ((right T).mpr ⟨Nat.le_refl _,le,stop⟩)
  let a := l.max ln
  let b := r.min rn
  have ha : a ≤ j ∧ ¬ P a := (left _).mp (List.max_mem ln)
  have hb : b ≤ T ∧ j ≤ b ∧ ¬ P b := (right _).mp (List.min_mem rn)
  have aj : a ≠ j := fun e => ha.2 (e.symm ▸ yes)
  have bj : b ≠ j := fun e => hb.2.2 (e.symm ▸ yes)
  refine ⟨a,b,by omega,ha.2,hb.2.2,?_⟩
  intro i low high
  apply Classical.byContradiction
  intro no
  by_cases small : i ≤ j
  · have : i ≤ a := List.le_max_of_mem ((left _).mpr ⟨small,no⟩)
    omega
  · have : b ≤ i := List.min_le_of_mem ((right _).mpr ⟨by omega,by omega,no⟩)
    omega

/-- A smaller capped sum would require a drop of at least two target
    entries inside an interval where every capped sum disagrees. -/
private theorem no_smaller {v : List Nat} (sum : v.sum = V.sum)
    (agree : ∀ w, Window V w → ∃ j, Contains w j ∧ capped j v = capped j V) (j : Nat) :
    capped j V ≤ capped j v := by
  by_cases late : V.sum ≤ j
  · rw [(ends V).2 j late, (ends v).2 j (by omega), sum]; exact Nat.le_refl _
  apply Classical.byContradiction
  intro fail
  obtain ⟨a,b,ab,lo,hi,strict⟩ :=
    segment (P := fun i => capped i v < capped i V) (T := V.sum) (j := j)
      (by rw [(ends V).1]; omega)
      (by rw [(ends V).2 _ (by omega),(ends v).2 _ (by omega)]; omega)
      (by omega) (by omega)
  have left := strict (a+1) (by omega) (by omega)
  have right := strict (b-1) (by omega) (by omega)
  have va := step v a
  have vb := step v (b-1)
  have ta := step V a
  have tb := step V (b-1)
  rw [show b-1+1 = b by omega] at vb tb
  have mono := slope_le v (show a ≤ b-1 by omega)
  have drop : slope (b-1) V + 2 ≤ slope a V := by omega
  obtain ⟨w,win,wl,wh⟩ := drop_window drop
  obtain ⟨i,⟨li,ih⟩,eq⟩ := agree w win
  have := strict i (by omega) (by omega)
  omega

/-- Once the rival dominates at every cap, a strictly larger run
    requires target drops at its two endpoints. Zero is the sentinel. -/
private theorem no_larger {v : List Nat} (sum : v.sum = V.sum)
    (agree : ∀ w, Window V w → ∃ j, Contains w j ∧ capped j v = capped j V) (j : Nat) :
    capped j v ≤ capped j V := by
  by_cases late : V.sum ≤ j
  · rw [(ends V).2 j late, (ends v).2 j (by omega), sum]; exact Nat.le_refl _
  apply Classical.byContradiction
  intro fail
  obtain ⟨a,b,ab,lo,hi,strict⟩ :=
    segment (P := fun i => capped i V < capped i v) (T := V.sum) (j := j)
      (by rw [(ends v).1]; omega)
      (by rw [(ends V).2 _ (by omega),(ends v).2 _ (by omega)]; omega)
      (by omega) (by omega)
  have sa : Support V a := by
    by_cases zero : a = 0
    · exact Or.inl zero
    have left := strict (a+1) (by omega) (by omega)
    have outer := no_smaller sum agree (a-1)
    have va := step v a
    have ta := step V a
    have vb := step v (a-1)
    have tb := step V (a-1)
    have mono := slope_le v (show a-1 ≤ a by omega)
    have count := slope_drop V (a-1)
    rw [show a-1+1 = a by omega] at vb tb count
    exact Or.inr (List.count_pos_iff.mp (by omega))
  have sb : b ∈ V := by
    have right := strict (b-1) (by omega) (by omega)
    have outer := no_smaller sum agree (b+1)
    have va := step v b
    have ta := step V b
    have vb := step v (b-1)
    have tb := step V (b-1)
    have mono := slope_le v (show b-1 ≤ b by omega)
    have count := slope_drop V (b-1)
    rw [show b-1+1 = b by omega] at vb tb count
    exact List.count_pos_iff.mp (by omega)
  obtain ⟨w,win,wl,wh⟩ := inside_open sa sb ab
  obtain ⟨i,⟨li,ih⟩,eq⟩ := agree w win
  have := strict i (by omega) (by omega)
  omega


/-- Agreement at one cap in every window determines every capped sum,
    then every multiplicity by taking two successive differences. -/
theorem capped_sufficient {v : List Nat} (sum : v.sum = V.sum)
    (pv : ∀ d ∈ V, 0 < d) (pos : ∀ d ∈ v, 0 < d)
    (agree : ∀ w, Window V w → ∃ j, Contains w j ∧ capped j v = capped j V) :
    v.Perm V := by
  have eq (j : Nat) : capped j v = capped j V :=
    Nat.le_antisymm (no_larger sum agree j) (no_smaller sum agree j)
  have slopes (j : Nat) : slope j v = slope j V := by
    have a := step v j
    have b := step V j
    rw [eq j, eq (j+1)] at a
    omega
  apply List.perm_iff_count.mpr
  intro d
  cases d with
  | zero =>
    have ha : 0 ∉ v := fun m => by have := pos _ m; omega
    have hb : 0 ∉ V := fun m => by have := pv _ m; omega
    rw [List.count_eq_zero_of_not_mem ha,List.count_eq_zero_of_not_mem hb]
  | succ j =>
    have a := slope_drop v j
    have b := slope_drop V j
    rw [slopes j, slopes (j+1)] at a
    omega

theorem limits {w : Nat × Nat} (win : Window V w) : w.1 ≤ w.2 ∧ w.2 ≤ V.sum := by
  rcases win with ⟨_,le,_,m,_⟩ | ⟨eq,m,_⟩ | ⟨eq,_,m,_⟩
  · have := cost_le m
    omega
  · have := cost_le m
    omega
  · have := cost_le m
    omega

private theorem capped_lower {i : Nat} (hi : i ≤ k) (v : List Nat) :
    2*capped (k-i) v + lower k i v = 2*v.sum := by
  unfold capped
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [List.map_cons,List.sum_cons,lower,List.sum_cons]
    omega

/-- Equal raw offsets suffice for the repeat step. Even the rival's
    raises can differ provided the two totals are fixed. -/
theorem sufficient {h v : List Nat} (fit : H.sum + V.sum ≤ k)
    (pv : ∀ z ∈ V, 0 < z) (valid : ∀ i ∈ xs, i ≤ k)
    (cover : Covers k V xs) (hs : h.sum = H.sum) (vs : v.sum = V.sum)
    (pos : ∀ z ∈ v, 0 < z)
    (agree : ∀ i ∈ xs, offset k h v i = offset k H V i) :
    v.Perm V := by
  apply capped_sufficient vs pv pos
  intro w win
  obtain ⟨i,mi,inside⟩ := cover _ win
  refine ⟨k-i,inside,?_⟩
  have hi := valid i mi
  have late := Nat.le_trans inside.2 (limits win).2
  have quiet (l : List Nat) (e : l.sum = H.sum) : upper i l = 0 := by
    apply (upper_zero _ _).mpr
    intro x mx
    have := cost_le mx
    omega
  have one := offset_identity fit hi
  have two := offset_identity (h := h) (v := v) (by omega) hi
  rw [quiet H rfl] at one
  rw [quiet h hs,agree _ mi] at two
  have a := capped_lower hi v
  have b := capped_lower hi V
  omega

/-- Characterisation of all identifying samples with fixed raises. -/
theorem recovers_iff (fit : H.sum + V.sum ≤ k) (pv : ∀ z ∈ V, 0 < z) :
    Recovers k H V xs ↔ (∀ i ∈ xs, i ≤ k) ∧ Covers k V xs := by
  constructor
  · intro id
    exact ⟨id.1,fun _ win => hit_fixed win pv fit id⟩
  · rintro ⟨valid,cover⟩
    exact ⟨valid,fun _ vs pos eq => sufficient fit pv valid cover rfl vs pos eq⟩

/-- A minimum sample takes the first integer cap in each window. -/
def positions (k : Nat) (V : List Nat) : List Nat :=
  (windows V).map (fun w => k-w.1)

theorem minimum (fit : H.sum + V.sum ≤ k) (pv : ∀ z ∈ V, 0 < z) :
    Recovers k H V (positions k V) ∧
    (positions k V).length = (windows V).length ∧
    ∀ ys, Recovers k H V ys → (windows V).length ≤ ys.length := by
  refine ⟨(recovers_iff fit pv).mpr ⟨?_,?_⟩, by simp [positions],
    fun _ id => count_le ((recovers_iff fit pv).mp id).2⟩
  · intro i mem
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
    omega
  · intro w win
    have cap := limits win
    refine ⟨k-w.1,List.mem_map.mpr ⟨w,mem_windows.mpr win,rfl⟩,?_⟩
    rw [Nat.sub_sub_self (by omega : w.1 ≤ k)]
    exact ⟨Nat.le_refl _,cap.1⟩

end PrimeGeometry.Squares.ReadingWindows
