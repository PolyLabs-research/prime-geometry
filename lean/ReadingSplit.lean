import ReadingChange

/-!
# Separating the cost of the two fixed-total tests

In any certificate, readings before the raise total already identify
the raises at fixed total. All repeat windows are strictly later in
cap coordinates. When the late list is tight, every cap lies in a
window. If the middle reading is late too, it has to be the largest
repeat cap.
-/

namespace PrimeGeometry.Squares.ReadingSplit
open ReadingChange ReadingSharp ReadingWindows

variable {k c d x y : Nat} {H V P Q xs : List Nat}

private theorem pair (hx : x ∈ V) (hy : y ∈ V.erase x) : x+y ≤ V.sum := by
  have := cost_le hy
  have eq := (List.perm_cons_erase hx).sum_nat
  rw [List.sum_cons] at eq
  omega

/-- Every cap in a window is below the repeat total. A window reaching
    the largest size d requires at least two repeats totalling 2d−1 or more. -/
theorem cap_bound {w : Nat × Nat} (pv : Pos V) (win : Window V w)
    (inside : Contains w c) (top : ∀ a ∈ V, a ≤ d) :
    c < V.sum ∧ c ≤ d ∧ (d ≤ c → 2*d ≤ V.sum+1) := by
  obtain ⟨lo,hi⟩ := inside
  rcases win with gap | ⟨eq,mem,many | next⟩ | ⟨eq,tw⟩
  · have m := gap.2.2.2.1
    have := cost_le m
    have := top _ m
    omega
  · have hm : w.1 ∈ V.erase w.1 := by
      rw [← List.count_pos_iff, List.count_erase_self]
      omega
    have := pair mem hm
    have := top _ mem
    have := pv _ mem
    omega
  · have m := next.2
    have := cost_le m
    have := top _ m
    omega
  · have m := tw.2.1
    have hn : w.1+1 ∈ V.erase w.1 := (List.mem_erase_of_ne (by omega)).mpr m
    have := pair tw.1 hn
    have := top _ m
    have := pv _ tw.1
    omega

theorem to_cover (fit : V.sum ≤ k) (late : Late V Q) :
    Covers k V (Q.map (fun c => k-c)) := by
  intro w win
  obtain ⟨c,m,h⟩ := late _ win
  have lc := Nat.le_trans h.2 (limits win).2
  exact ⟨k-c, List.mem_map_of_mem m, by rw [Nat.sub_sub_self (by omega : c ≤ k)]; exact h⟩

theorem late_lower (late : Late V Q) : (windows V).length ≤ Q.length := by
  simpa using count_le (to_cover (Nat.le_refl _) late)

theorem tight {q : Nat} (late : Late V Q) (small : Q.length ≤ (windows V).length)
    (mem : q ∈ Q) : ∃ w, Window V w ∧ Contains w q := by
  apply Classical.byContradiction
  intro no
  have other : Late V (Q.erase q) := by
    intro w win
    obtain ⟨z,m,h⟩ := late w win
    exact ⟨z,(List.mem_erase_of_ne (by rintro rfl; exact no ⟨w,win,h⟩)).mpr m,h⟩
  have := late_lower other
  rw [List.length_erase_of_mem mem] at this
  have := List.length_pos_of_mem mem
  omega

/-- Split any certificate into early indices and late caps. -/
theorem split (fit : H.sum + V.sum ≤ k) (ph : Pos H) (pv : Pos V)
    (id : Identifies k H V xs) :
    ∃ P Q, Early H P ∧ Late V Q ∧ P.length + Q.length = xs.length ∧
      Identifies k H V (tests k P Q) := by
  let f := fun i => decide (i < H.sum)
  let P := xs.filter f
  let Y := xs.filter (fun i => !f i)
  let Q := Y.map (fun i => k-i)
  have early (i : Nat) : i ∈ P ↔ i ∈ xs ∧ i < H.sum := by simp [P,f]
  have rest (i : Nat) : i ∈ Y ↔ i ∈ xs ∧ H.sum ≤ i := by simp [Y,f]
  have len : (P ++ Y).Perm xs := List.filter_append_perm f xs
  refine ⟨P,Q,⟨fun _ m => ((early _).mp m).2, ?_⟩, ?_, ?_, ?_⟩
  · intro h total pos eq
    refine (id.2 h V (by omega) pos pv ?_).1
    intro i m
    have same : upper i h = upper i H := by
      by_cases lt : i < H.sum
      · exact eq i ((early i).mpr ⟨m,lt⟩)
      · rw [(upper_zero i h).mpr (fun _ hm => by have := cost_le hm; omega),
            (upper_zero i H).mpr (fun _ hm => by have := cost_le hm; omega)]
    have one := offset_identity fit (id.1 _ m)
    have two := offset_identity (h := h) (v := V) (by omega) (id.1 _ m)
    omega
  · intro w win
    obtain ⟨i,mi,h⟩ := hit win ph pv fit id
    have := Nat.le_trans h.2 (limits win).2
    exact ⟨k-i,List.mem_map_of_mem ((rest i).mpr ⟨mi,by omega⟩),h⟩
  · simpa [Q] using len.length_eq
  · constructor
    · intro i m
      rcases List.mem_append.mp m with a | b
      · exact id.1 i ((early _).mp a).1
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
        omega
    · intro h v cost a b eq
      apply id.2 h v cost a b
      intro i m
      apply eq
      by_cases low : i < H.sum
      · exact List.mem_append_left _ ((early _).mpr ⟨m,low⟩)
      · have mi : k-i ∈ Q := List.mem_map_of_mem ((rest i).mpr ⟨m,by omega⟩)
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_,mi,Nat.sub_sub_self (id.1 _ m)⟩)


/-- In the only remaining tight case the right tests include the
    largest repeat cap. For the empty repeat list use the free cap zero. -/
theorem last (fit : H.sum + V.sum ≤ k) (ph : Pos H) (pv : Pos V)
    (late : Late V Q) (small : Q.length ≤ (windows V).length)
    (active : ∀ i ∈ P, ∃ a ∈ H, i < a) (id : Identifies k H V (tests k P Q)) :
    ∃ d : Nat, (∀ a ∈ V, a ≤ d) ∧ d ≤ V.sum ∧ (∀ c ∈ Q, c ≤ d) ∧
      (d = 0 ∨ d ∈ Q) ∧ 2*d ≤ V.sum+1 := by
  let d := (0::V).max (by simp)
  have top : ∀ a ∈ V, a ≤ d := fun _ m => List.le_max_of_mem (List.mem_cons_of_mem 0 m)
  have bounds : ∀ c ∈ Q, c ≤ d ∧ (d ≤ c → 2*d ≤ V.sum+1) := by
    intro c m
    obtain ⟨w,win,inside⟩ := tight late small m
    exact (cap_bound pv win inside top).2
  have md : d ∈ 0 :: V := List.max_mem (by simp)
  refine ⟨d,top,?_,fun _ m => (bounds _ m).1,?_⟩
  · rcases List.mem_cons.mp md with e | m
    · omega
    · exact cost_le m
  rcases List.mem_cons.mp md with e | m
  · exact ⟨.inl e,by omega⟩
  have ne : V ≠ [] := by intro eq; simp [eq] at m
  obtain ⟨i,mi,h,v⟩ := ReadingHeight.forced_middle ne ph pv fit id
  rcases List.mem_append.mp mi with a | b
  · obtain ⟨x,mx,lt⟩ := active _ a
    have := h _ mx
    omega
  · obtain ⟨c,cm,rfl⟩ := List.mem_map.mp b
    have := v _ m
    have le := (bounds c cm).1
    exact ⟨.inr ((show c = d by omega) ▸ cm),(bounds _ cm).2 (by omega)⟩

private theorem even_loss (k i : Nat) (v : List Nat) : ∃ n, lower k i v = 2*n := by
  induction v with
  | nil => exact ⟨0,rfl⟩
  | cons d t ih =>
    obtain ⟨n, eq⟩ := ih
    exact ⟨i+d-k+n, by rw [lower,eq,Nat.mul_add]⟩

private theorem even_quiet {h : List Nat} {i : Nat} (small : h.sum ≤ 2*i+1)
    (even : upper i h % 2 = 0) : upper i h = 0 := by
  induction h with
  | nil => rfl
  | cons x t ih =>
    rw [List.sum_cons] at small
    rw [upper] at even ⊢
    split <;> rename_i live
    · have rest := (upper_zero i t).mpr (fun _ m => by have := cost_le m; omega)
      rw [ite_eq_left live,rest] at even
      omega
    · rw [ite_eq_right live, Nat.zero_add] at even
      exact Nat.zero_add _ |>.trans (ih (by omega) even)

/-- At the top cap an even active contribution would need at least
    two raises larger than the index. The window precludes this. -/
theorem no_less {h v : List Nat} (fit : H.sum + V.sum ≤ k)
    (cap : ∀ a ∈ V, a ≤ d) (wide : 2*d ≤ V.sum+1)
    (cost : h.sum + v.sum = H.sum + V.sum)
    (same : offset k h v (k-d) = offset k H V (k-d)) :
    V.sum ≤ v.sum := by
  have hi : k-d ≤ k := by omega
  have one := offset_identity fit hi
  have two := offset_identity (h := h) (v := v) (by omega) hi
  have z := (lower_zero k (k-d) V).mpr (fun _ m => by have := cap _ m; omega)
  have u := (upper_zero (k-d) H).mpr (fun _ m => by have := cost_le m; omega)
  obtain ⟨n,loss⟩ := even_loss k (k-d) v
  have := even_quiet (h := h) (i := k-d) (by omega) (by omega)
  omega


/-- A window containing the top cap either uses a tie or the top
    endpoint of a two-size run disjoint from the sentinel zero. -/
theorem shape (pv : Pos V) (late : Late V Q) (small : Q.length ≤ (windows V).length)
    (top : ∀ a ∈ V, a ≤ d) (incl : d = 0 ∨ d ∈ Q) :
    d = 0 ∨ (d ∈ V ∧ (2 ≤ V.count d ∨ (3 ≤ d ∧ 2*d ≤ V.sum+1 ∧ Twins V (d-1)))) := by
  rcases incl with z | m
  · exact .inl z
  obtain ⟨w,win,inw⟩ := tight late small m
  have wide := (cap_bound pv win inw top).2.2 (Nat.le_refl _)
  obtain ⟨lo,hi⟩ := inw
  right
  rcases win with gap | ⟨eq,mem,many | next⟩ | ⟨eq,tw⟩
  · have := top _ gap.2.2.2.1
    omega
  · rw [show d = w.1 by omega]
    exact ⟨mem,.inl many⟩
  · have := top _ next.2
    omega
  · have next := tw.2.1
    have high := top _ next
    have pos := pv _ tw.1
    have prev := tw.2.2.2.2.1
    have one : w.1 - 1 ≠ 0 := fun e => prev (.inl e)
    have e : d = w.1 + 1 := by omega
    exact ⟨e.symm ▸ next, .inr ⟨by omega,wide,by rw [show d-1 = w.1 by omega]; exact tw⟩⟩

/-- A shared final zero is safe to add or remove. -/
theorem terminal {h v : List Nat} (fit : H.sum + V.sum ≤ k)
    (cost : h.sum+v.sum = H.sum+V.sum) : offset k h v k = offset k H V k := by
  have atEnd (a b : List Nat) (small : a.sum+b.sum ≤ k) : offset k a b k = 0 := by
    have h := offset_identity small (Nat.le_refl _)
    have up := (upper_zero k a).mpr (fun _ m => by have := cost_le m; omega)
    have lo : lower k k b = 2*b.sum := by
      clear h small
      induction b with
      | nil => rfl
      | cons x b ih =>
        rw [lower,List.sum_cons]
        omega
    omega
  rw [atEnd h v (by omega),atEnd H V fit]

theorem add_cap {h v : List Nat} (fit : H.sum + V.sum ≤ k)
    (incl : d = 0 ∨ d ∈ Q) (cost : h.sum+v.sum = H.sum+V.sum)
    (agree : ∀ i ∈ tests k P Q, offset k h v i = offset k H V i) :
    ∀ i ∈ tests k P (d::Q), offset k h v i = offset k H V i := by
  intro i mi
  rcases List.mem_append.mp mi with a | b
  · exact agree _ (List.mem_append_left _ a)
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp b
  have known : c = 0 ∨ c ∈ Q := by
    rcases List.mem_cons.mp m with rfl | mem
    · exact incl
    · exact .inr mem
  rcases known with rfl | mc
  · exact terminal fit cost
  · exact agree _ (List.mem_append_right _ (List.mem_map_of_mem mc))

theorem tests_valid (fit : H.sum + V.sum ≤ k) (early : Early H P) :
    ∀ i ∈ tests k P Q, i ≤ k := by
  intro i m
  rcases List.mem_append.mp m with a | b
  · have := early.1 _ a
    omega
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
  omega

theorem recover {h v : List Nat} (fit : H.sum + V.sum ≤ k) (pv : Pos V)
    (early : Early H P) (late : Late V Q)
    (cost : h.sum+v.sum = H.sum+V.sum) (ah : Pos h) (av : Pos v)
    (total : v.sum = V.sum)
    (agree : ∀ i ∈ tests k P Q, offset k h v i = offset k H V i) :
    h.Perm H ∧ v.Perm V := by
  have valid := tests_valid (Q := Q) fit early
  have cover : Covers k V (tests k P Q) := by
    intro w win
    obtain ⟨i,mi,inside⟩ := to_cover (by omega : V.sum ≤ k) late w win
    exact ⟨i,List.mem_append_right _ mi,inside⟩
  refine ⟨early.2 h (by omega) ah ?_,
    ReadingWindows.sufficient fit pv valid cover (by omega) total av agree⟩
  intro i m
  have eq := agree i (List.mem_append_left _ m)
  have hi := early.1 i m
  have one := offset_identity (i := i) fit (by omega)
  have two := offset_identity (h := h) (v := v) (k := k) (i := i) (by omega) (by omega)
  have := (lower_zero k i V).mpr (fun _ mem => by have := cost_le mem; omega)
  have := (lower_zero k i v).mpr (fun _ mem => by have := cost_le mem; omega)
  omega

end PrimeGeometry.Squares.ReadingSplit
