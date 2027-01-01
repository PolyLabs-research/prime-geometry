import ReadingChange
import ReadingRaises

/-!
# Combining readings at the two ends

Use the right endpoint of each repeat window. The last cap then either
leaves every repeat whole or clips a single unit. Together with a
reading after the last raise, this constrains both unknown totals.
-/

namespace PrimeGeometry.Squares.ReadingPlateau

open ReadingSharp (Identifies)
open ReadingWindows
open ReadingChange

variable {H V P h v xs : List Nat} {k i j a d : Nat}

/-- Read the largest cap in each window. -/
def right (k : Nat) (V : List Nat) :=
  (windows V).map (fun w => k-w.2)

theorem right_valid (k : Nat) (V : List Nat) : ∀ i ∈ right k V, i ≤ k := by
  intro i m
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
  omega

theorem right_covers (fit : V.sum ≤ k) : Covers k V (right k V) := by
  intro w win
  have cap := limits win
  refine ⟨k-w.2,List.mem_map.mpr ⟨w,mem_windows.mpr win,rfl⟩,?_⟩
  rw [Nat.sub_sub_self (by omega : w.2 ≤ k)]
  exact ⟨cap.1,Nat.le_refl _⟩

private theorem lower_perm (p : v.Perm V) :
    lower k i v = lower k i V := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [lower,lower,ih]
  | swap _ _ _ => simp only [lower]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem right_forced (f : Forced V d) : k-d ∈ right k V :=
  List.mem_map.mpr ⟨(d,d),mem_windows.mpr (Or.inr (Or.inl ⟨rfl,f⟩)),rfl⟩

/-- If the maximum occurs only once, its predecessor either ends
    a gap, is itself forced, or starts a window of two adjacent costs. -/
private theorem unique_top (big : 2 ≤ V.sum) (pv : ∀ x ∈ V, 0 < x)
    (top : ∀ x ∈ V, x ≤ d) (hd : d ∈ V) (once : V.count d = 1) :
    k-(d-1) ∈ right k V ∨ (k-d ∈ right k V ∧ 2*d ≤ V.sum+1) := by
  have pos := pv _ hd
  have sum := (List.perm_cons_erase hd).sum_nat
  rw [List.sum_cons] at sum
  have below : ∀ x ∈ V.erase d, x < d := by
    intro x m
    have := top x (List.mem_of_mem_erase m)
    have ne : x ≠ d := by
      intro eq
      subst x
      have n := List.count_pos_iff.mpr m
      rw [List.count_erase_self,once] at n
      omega
    omega
  have prev : ∃ y, Support V y ∧ y < d ∧ (∀ x ∈ V.erase d, x ≤ y) ∧ y ≤ (V.erase d).sum := by
    by_cases emp : V.erase d = []
    · exact ⟨0,Or.inl rfl,pos,by simp [emp],Nat.zero_le _⟩
    have m := List.max_mem emp
    exact ⟨_,Or.inr (List.mem_of_mem_erase m),below _ m,
      fun _ mx => List.le_max_of_mem mx,cost_le m⟩
  obtain ⟨y,sy,lt,last,le⟩ := prev
  by_cases gap : y+1 < d
  · have win : Gap V (y+1) (d-1) := by
      refine ⟨by omega,by omega,by simpa using sy,by simpa [Nat.sub_add_cancel pos] using hd,?_⟩
      intro x mx
      by_cases eq : x = d
      · omega
      have := last _ ((List.mem_erase_of_ne eq).mpr mx)
      omega
    exact .inl (List.mem_map.mpr ⟨(y+1,d-1),mem_windows.mpr (Or.inl win),rfl⟩)
  have eq : y+1 = d := by omega
  have my : y ∈ V := by
    rcases sy with zero | m
    · have emp : V.erase d = [] := List.eq_nil_iff_forall_not_mem.mpr (by
        intro x mx
        have := last x mx
        have := pv x (List.mem_of_mem_erase mx)
        omega)
      rw [emp,List.sum_nil] at sum
      omega
    · exact m
  by_cases f : Forced V y
  · left
    rw [show d-1 = y by omega]
    exact right_forced f
  have one : V.count y = 1 := by
    have := List.count_pos_iff.mpr my
    have : ¬ 2 ≤ V.count y := fun m => f ⟨my,.inl m⟩
    omega
  have next : y+1 ∈ V := eq.symm ▸ hd
  have twin : Twins V y := by
    refine ⟨my,next,one,by rwa [eq],fun s => f ⟨my,.inr ⟨s,next⟩⟩,?_⟩
    intro m
    have := top _ m
    omega
  right
  refine ⟨?_,by omega⟩
  rw [← eq]
  exact List.mem_map.mpr ⟨(y,y+1),mem_windows.mpr (Or.inr (Or.inr ⟨rfl,twin⟩)),rfl⟩

/-- A repeat total at least two gives a cap with loss at most one.
    In the lossless case the position is late enough that at most
    one raise could still contribute. -/
private theorem endpoint (big : 2 ≤ V.sum) (pv : ∀ x ∈ V, 0 < x) (fit : V.sum ≤ k) :
    ∃ j ∈ right k V, k-V.sum ≤ j ∧
      (lower k j V = 2 ∨ (lower k j V = 0 ∧ k ≤ 2*j+1)) ∧
      (2 ≤ V.length → 2*(k-j) + lower k j V < 2*V.sum) := by
  have ne : V ≠ [] := fun e => by simp [e] at big
  let d := V.max ne
  have hd : d ∈ V := List.max_mem ne
  have top : ∀ x ∈ V, x ≤ d := fun _ m => List.le_max_of_mem m
  have pos := pv d hd
  have bound := cost_le hd
  have perm := List.perm_cons_erase hd
  have sum := perm.sum_nat
  rw [List.sum_cons] at sum
  have many (len : 2 ≤ V.length) : d < V.sum := by
    have eq := perm.length_eq
    rw [List.length_cons] at eq
    have m := List.max_mem (List.length_pos_iff.mp (by omega : 0 < (V.erase d).length))
    have := pv _ (List.mem_of_mem_erase m)
    have := cost_le m
    omega
  by_cases full : k-d ∈ right k V ∧ 2*d ≤ V.sum+1
  · have zero := (lower_zero k (k-d) V).mpr (fun _ m => by have := top _ m; omega)
    exact ⟨k-d,full.1,by omega,.inr ⟨zero,by omega⟩,fun len => by have := many len; omega⟩
  have once : V.count d = 1 := by
    have := List.count_pos_iff.mpr hd
    by_cases count : 2 ≤ V.count d
    · have m : d ∈ V.erase d := List.count_pos_iff.mp (by rw [List.count_erase_self]; omega)
      have := cost_le m
      exact (full ⟨right_forced ⟨hd,.inl count⟩,by omega⟩).elim
    omega
  have mem := (unique_top (k := k) big pv top hd once).resolve_right full
  let j := k-(d-1)
  have loss : lower k j V = 2 := by
    have zero := (lower_zero k j (V.erase d)).mpr (by
      intro x m
      have := top _ (List.mem_of_mem_erase m)
      have ne : x ≠ d := by
        intro e
        subst x
        have := List.count_pos_iff.mpr m
        rw [List.count_erase_self,once] at this
        omega
      unfold j
      omega)
    rw [lower_perm perm, lower, zero]
    unfold j
    omega
  exact ⟨j,mem,by unfold j; omega,.inl loss,
    fun len => by have := many len; unfold j at *; omega⟩

private theorem zero_lower (fit : i+v.sum ≤ k) : lower k i v = 0 :=
  (lower_zero k i v).mpr (fun _ m => by have := cost_le m; omega)

private theorem zero_upper (fit : h.sum ≤ i) : upper i h = 0 :=
  (upper_zero i h).mpr (fun _ m => Nat.le_trans (cost_le m) fit)

/-- An even nonzero raise contribution needs room for two active raises. -/
private theorem even_quiet (small : h.sum ≤ 2*i+1) (even : upper i h % 2 = 0) :
    upper i h = 0 := by
  induction h with
  | nil => rfl
  | cons x t ih =>
    rw [List.sum_cons] at small
    rw [upper] at even ⊢
    by_cases live : i < x
    · have rest := zero_upper (h := t) (i := i) (by omega)
      rw [ite_eq_left live, rest] at even
      omega
    · rw [ite_eq_right live, Nat.zero_add] at even ⊢
      exact ih (by omega) even

/-- After position one each remaining raise has weight at least three. -/
private theorem drop (lo : 1 ≤ i) (le : i ≤ j) (h : List Nat) :
    upper i h = upper j h ∨ upper j h + 3 ≤ upper i h := by
  induction h with
  | nil => exact .inl rfl
  | cons x t ih =>
    simp only [upper]
    split <;> split <;> omega

private theorem at_right (fit : H.sum + V.sum ≤ k)
    (cost : h.sum + v.sum = H.sum + V.sum)
    (agree : ∀ j ∈ right k V, offset k h v j = offset k H V j)
    (mem : j ∈ right k V) (late : k-V.sum ≤ j) :
    2*V.sum + lower k j v = 2*v.sum + upper j h + lower k j V := by
  have hj := right_valid _ _ _ mem
  have target := offset_identity fit hj
  have rival := offset_identity (h := h) (v := v) (by omega) hj
  rw [zero_upper (by omega)] at target
  rw [agree _ mem] at rival
  omega

/-- If the rival repeat total were smaller, two raises would still
    be active at i. Neither can disappear by the last cap since the
    whole observed fall is at most two. -/
private theorem not_smaller (fit : H.sum + V.sum ≤ k) (pv : Pos V)
    (cost : h.sum + v.sum = H.sum + V.sum)
    (lo : 1 ≤ i) (room : i+V.sum ≤ k)
    (plain : 2*V.sum + lower k i v = 2*v.sum + upper i h)
    (agree : ∀ j ∈ right k V, offset k h v j = offset k H V j) :
    V.sum ≤ v.sum := by
  apply Nat.le_of_not_gt
  intro less
  rw [zero_lower (by omega)] at plain
  have live : 0 < upper i h := by omega
  have big : 2 ≤ V.sum := by
    have gap := drop lo (Nat.le_max_left i h.sum) h
    rw [zero_upper (Nat.le_max_right _ _)] at gap
    omega
  obtain ⟨j,mem,late,endpt,_⟩ := endpoint (k := k) big pv (by omega)
  have eq := at_right fit cost agree mem late
  have still : upper i h = upper j h := by
    have := drop lo (show i ≤ j by omega) h
    omega
  have long : j < h.sum := Nat.lt_of_not_ge (fun le => by
    have := zero_upper le
    omega)
  rw [zero_lower (by omega)] at eq
  have quiet := even_quiet (i := j) (h := h) (by omega) (by omega)
  omega

private theorem lower_bound (hi : i ≤ k) (v : List Nat) : lower k i v ≤ 2*v.sum := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    rw [lower,List.sum_cons]
    omega

private theorem length_le (pv : Pos V) : V.length ≤ V.sum := by
  induction V with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have := pv x (by simp)
    have := ih (fun y m => pv y (by simp [m]))
    rw [List.length_cons, List.sum_cons]
    omega

/-- A larger repeat total would have to clip at i. One clipped
    repeat alone contributes the entire cap, so this can only
    happen when i+V.sum=k. For a single unit raise the only such
    rival has one giant repeat, exposed by the last cap. -/
private theorem not_larger (fit : H.sum + V.sum ≤ k) (pv : Pos V)
    (cost : h.sum + v.sum = H.sum + V.sum)
    (room : i+V.sum ≤ k)
    (safe : i+V.sum < k ∨ (H.sum = 1 ∧ 2 ≤ V.length))
    (plain : 2*V.sum + lower k i v = 2*v.sum + upper i h)
    (agree : ∀ j ∈ right k V, offset k h v j = offset k H V j) :
    v.sum ≤ V.sum := by
  apply Nat.le_of_not_gt
  intro more
  have clipped : ∃ x ∈ v, k < i+x := by
    apply Classical.byContradiction
    intro miss
    have zero := (lower_zero k i v).mpr (fun x m =>
      Nat.le_of_not_gt (fun gt => miss ⟨x,m,gt⟩))
    omega
  obtain ⟨x,m,large⟩ := clipped
  have p := List.perm_cons_erase m
  have sum := p.sum_nat
  rw [List.sum_cons] at sum
  have bound := lower_bound (i := i) (k := k) (by omega) (v.erase x)
  rw [lower_perm p,lower] at plain
  have tight : i + V.sum = k := by omega
  have many : 2 ≤ V.length := by omega
  have big : 2 ≤ V.sum := Nat.le_trans many (length_le pv)
  obtain ⟨j,mem,late,_,largeV⟩ := endpoint (k := k) big pv (by omega)
  have target := largeV many
  have eq := at_right fit cost agree mem late
  rw [lower_perm p,lower,zero_upper (by omega)] at eq
  omega

/-- At an early plateau the target has neither active raises nor
    clipped repeats. Agreement here and at the window endpoints
    fixes both totals. -/
private theorem total (fit : H.sum + V.sum ≤ k) (pv : Pos V)
    (cost : h.sum + v.sum = H.sum + V.sum)
    (lo : 1 ≤ i) (room : i+V.sum ≤ k) (done : ∀ a ∈ H, a ≤ i)
    (safe : i+V.sum < k ∨ (H.sum = 1 ∧ 2 ≤ V.length))
    (same : offset k h v i = offset k H V i)
    (agree : ∀ j ∈ right k V, offset k h v j = offset k H V j) :
    v.sum = V.sum := by
  have plain : 2*V.sum + lower k i v = 2*v.sum + upper i h := by
    have target := offset_identity fit (i := i) (by omega)
    have rival := offset_identity (h := h) (v := v) (k := k) (i := i) (by omega) (by omega)
    rw [(upper_zero i H).mpr done,zero_lower room] at target
    rw [same] at rival
    omega
  exact Nat.le_antisymm (not_larger fit pv cost room safe plain agree)
    (not_smaller fit pv cost lo room plain agree)

private theorem recover_early (fit : H.sum + V.sum ≤ k) (early : Early H P)
    (hs : h.sum = H.sum) (vs : v.sum = V.sum) (pos : Pos h)
    (agree : ∀ j ∈ P, offset k h v j = offset k H V j) :
    h.Perm H := by
  apply early.2 h hs pos
  intro j mem
  have small := early.1 j mem
  have target := offset_identity fit (i := j) (by omega)
  have rival := offset_identity (h := h) (v := v) (k := k) (i := j) (by omega) (by omega)
  rw [zero_lower (by omega)] at target
  rw [agree _ mem,zero_lower (by omega)] at rival
  omega

private theorem combine (fit : H.sum + V.sum ≤ k) (pv : Pos V) (early : Early H P)
    (lo : 1 ≤ i) (room : i+V.sum ≤ k) (done : ∀ a ∈ H, a ≤ i)
    (safe : i+V.sum < k ∨ (H.sum = 1 ∧ 2 ≤ V.length))
    (valid : ∀ j ∈ xs, j ≤ k) (sub : P ⊆ xs) (mem : i ∈ xs) :
    Identifies k H V (xs ++ right k V) := by
  constructor
  · intro j m
    exact (List.mem_append.mp m).elim (valid j) (right_valid k V j)
  · intro h v cost pos posV agree
    have late : ∀ j ∈ right k V, offset k h v j = offset k H V j :=
      fun j m => agree _ (List.mem_append_right _ m)
    have vs := total fit pv cost lo room done safe (agree i (List.mem_append_left _ mem)) late
    have hs : h.sum = H.sum := by omega
    exact ⟨recover_early fit early hs vs pos (fun _ m => agree _ (List.mem_append_left _ (sub m))),
      sufficient fit pv (right_valid k V) (right_covers (by omega)) hs vs posV late⟩

/-- If an early reading already sees every raise ended, no additional
    position is needed for the two unknown totals. -/
theorem included (fit : H.sum + V.sum ≤ k) (ph : Pos H) (pv : Pos V)
    (early : Early H P) (plateau : ∃ i ∈ P, ∀ a ∈ H, a ≤ i) :
    ∃ xs, Identifies k H V xs ∧ xs.length ≤ P.length + (windows V).length := by
  obtain ⟨i,m,done⟩ := plateau
  have lt := early.1 i m
  have ne : H ≠ [] := fun eq => by simp [eq] at lt
  have lo := Nat.le_trans (ph _ (List.max_mem ne)) (done _ (List.max_mem ne))
  have valid : ∀ j ∈ P, j ≤ k := fun j n => by have := early.1 j n; omega
  refine ⟨_, combine fit pv early lo (by omega) done (.inl (by omega)) valid
    (fun _ hx => hx) m, ?_⟩
  simp [right]

private theorem append_one (fit : H.sum + V.sum ≤ k) (pv : Pos V) (early : Early H P)
    (lo : 1 ≤ i) (room : i+V.sum ≤ k) (done : ∀ a ∈ H, a ≤ i)
    (safe : i+V.sum < k ∨ (H.sum = 1 ∧ 2 ≤ V.length)) :
    ∃ xs, Identifies k H V xs ∧ xs.length ≤ P.length + (windows V).length + 1 := by
  have valid : ∀ j ∈ i::P, j ≤ k := by
    rw [List.forall_mem_cons]
    exact ⟨by omega,fun j m => by have := early.1 j m; omega⟩
  refine ⟨_, combine fit pv early lo room done safe valid
    (fun _ hx => List.mem_cons_of_mem _ hx) (by simp), ?_⟩
  simp [right]

/-- For no raises or a single nonunit raise, an explicit raise
    recovery list already meets the claimed bound. -/
private theorem few (fit : H.sum + V.sum ≤ k) (ph : Pos H) (pv : Pos V)
    (small : H.length ≤ P.length) :
    ∃ xs, Identifies k H V xs ∧ xs.length ≤ P.length + (windows V).length + 1 := by
  obtain ⟨ys,size,valid,recov⟩ := ReadingRaises.samples fit ph
  refine ⟨ys ++ right k V, ⟨?_,?_⟩,?_⟩
  · intro j m
    exact (List.mem_append.mp m).elim (valid j) (right_valid k V j)
  · intro h v cost pos posV agree
    obtain ⟨p,vs⟩ := recov h v cost pos (fun _ m => agree _ (List.mem_append_left _ m))
    exact ⟨p,sufficient fit pv (right_valid k V) (right_covers (by omega)) p.sum_nat vs posV
      (fun _ m => agree _ (List.mem_append_right _ m))⟩
  · simp [right]
    omega

private theorem at_least_one (ha : 2 ≤ a) (early : Early [a] P) : 1 ≤ P.length := by
  apply List.length_pos_iff.mpr
  intro empty
  subst P
  have p := early.2 [1,a-1] (by simp; omega) (by simp [Pos]; omega) (by simp)
  have := p.length_eq
  simp at this

/-- One extra reading suffices except possibly at full budget for
    a single unit raise and exactly one repeat. -/
theorem extra_if (fit : H.sum + V.sum ≤ k) (ph : Pos H) (pv : Pos V)
    (early : Early H P) (normal : H.sum + V.sum = k → ¬ (H = [1] ∧ V.length = 1)) :
    ∃ xs, Identifies k H V xs ∧ xs.length ≤ P.length + (windows V).length + 1 := by
  by_cases empty : H = []
  · exact few fit ph pv (by simp [empty])
  by_cases many : 2 ≤ H.length
  · let b := H.max empty
    have m : b ∈ H := List.max_mem empty
    have perm := List.perm_cons_erase m
    have n := perm.length_eq
    have sum := perm.sum_nat
    rw [List.length_cons] at n
    rw [List.sum_cons] at sum
    have rest := length_le (V := H.erase b) (fun x mx => ph x (List.mem_of_mem_erase mx))
    exact append_one fit pv early (ph b m) (by omega)
      (fun _ mx => List.le_max_of_mem mx) (.inl (by omega))
  have len : H.length = 1 := by have := List.length_pos_iff.mpr empty; omega
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len
  by_cases big : 2 ≤ a
  · exact few fit ph pv (by simpa using at_least_one big early)
  have one : a = 1 := by have := ph a (by simp); omega
  subst a
  by_cases emp : V = []
  · subst V
    obtain ⟨xs,size,valid,test⟩ := ReadingPure.samples (k := k) (H := [1])
      (by simpa using fit) ph
    refine ⟨xs, ⟨valid, fun h v cost => test h v (by simpa using cost)⟩, ?_⟩
    simp at size
    omega
  have room : 1 + V.sum ≤ k := by simpa using fit
  have safe : 1 + V.sum < k ∨ ([1].sum = 1 ∧ 2 ≤ V.length) := by
    by_cases eq : 1 + V.sum = k
    · have ne : V.length ≠ 1 := fun n => normal (by simpa using eq) ⟨rfl,n⟩
      have := List.length_pos_iff.mpr emp
      exact .inr ⟨rfl,by omega⟩
    omega
  exact append_one fit pv early (Nat.le_refl 1) room (by simp) safe

/-- Fixed-total readings plus one position suffice for every target
    outside the exceptional singleton family, including empty lists. -/
theorem extra (fit : H.sum + V.sum ≤ k) (ph : Pos H) (pv : Pos V)
    (early : Early H P) (normal : ¬ (H = [1] ∧ V.length = 1)) :
    ∃ xs, Identifies k H V xs ∧ xs.length ≤ P.length + (windows V).length + 1 :=
  extra_if fit ph pv early (fun _ => normal)

end PrimeGeometry.Squares.ReadingPlateau
