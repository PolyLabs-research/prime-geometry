import PairedOffsets

/-!
# Recovering the raises from offset readings

At unshifted positions the fall from the initial value of xᵢ+i²
is the cumulative weight of the raises already ended, each of size
a contributing 2a−1. Read this weight at every target raise size.
-/

namespace PrimeGeometry.Squares.ReadingRaises

/-- Cumulative weight of the raises of size at most i. -/
private def weight (i : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => (if a ≤ i then 2*a-1 else 0) + weight i l

private theorem balance {h : List Nat} (i : Nat) (pos : ∀ x ∈ h, 0 < x) :
    weight i h + upper i h + h.length = 2*h.sum := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    rw [List.forall_mem_cons] at pos
    have := ih pos.2
    rw [weight, upper, List.length_cons, List.sum_cons]
    split <;> split <;> omega

private theorem start {h : List Nat} (pos : ∀ x ∈ h, 0 < x) : weight 0 h = 0 := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    rw [List.forall_mem_cons] at pos
    rw [weight, ite_eq_right (show ¬ a ≤ 0 by omega), ih pos.2]

private def low (a : Nat) (l : List Nat) := l.filter (fun x => decide (x ≤ a))
private def high (a : Nat) (l : List Nat) := l.filter (fun x => !decide (x ≤ a))

private theorem partition (a : Nat) (l : List Nat) :
    (low a l ++ high a l).Perm l :=
  List.filter_append_perm _ _

private theorem lengths (a : Nat) (l : List Nat) :
    (low a l).length + (high a l).length = l.length := by
  simpa only [List.length_append] using (partition a l).length_eq

private theorem remove_low {a i : Nat} (le : a ≤ i) (l : List Nat) :
    weight a l + weight i (high a l) = weight i l := by
  unfold high
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases lx : x ≤ a
    · simp [List.filter, lx, Nat.le_trans lx le, weight]
      omega
    · simp [List.filter, lx, weight]
      omega

/-- At a cut a the contribution per ended raise is at most 2a−1,
    with equality only for the exact size a. -/
private theorem bound (l : List Nat) {a : Nat} (ha : 0 < a) :
    weight a l ≤ (low a l).length * (2*a-1) ∧
    (weight a l = (low a l).length * (2*a-1) → ∀ x ∈ low a l, x = a) := by
  unfold low
  induction l with
  | nil => simp [weight]
  | cons x l ih =>
    by_cases le : x ≤ a
    · simp only [List.filter_cons, le, decide_true, ite_true, weight, List.length_cons,
        Nat.add_mul, Nat.one_mul, List.forall_mem_cons]
      refine ⟨by omega, fun eq => ⟨by omega, ih.2 (by omega)⟩⟩
    · simpa [List.filter, le, weight] using ih

private theorem exact_weight (l : List Nat) (a : Nat) (small : ∀ x ∈ l, a ≤ x) :
    weight a l = (low a l).length * (2*a-1) := by
  unfold low
  induction l with
  | nil => simp [weight]
  | cons x l ih =>
    rw [List.forall_mem_cons] at small
    by_cases le : x ≤ a
    · simp [List.filter, le, weight, ih small.2, Nat.add_mul]
      omega
    · simpa [List.filter, le, weight] using ih small.2

/-- Matching the running weight at every target cost requires at
    least as many raises. Equality recovers the complete list. -/
private theorem recover {H h : List Nat} (pos : ∀ x ∈ H, 0 < x)
    (same : ∀ i ∈ H, weight i h = weight i H) :
    H.length ≤ h.length ∧ (h.length = H.length → h.Perm H) := by
  by_cases empty : H = []
  · subst H
    simp
  let a := H.min empty
  have mem : a ∈ H := List.min_mem empty
  have ha := pos a mem
  have small : ∀ x ∈ H, a ≤ x := fun _ hx => List.min_le_of_mem hx
  have exact := exact_weight H a small
  have matchA := same a mem
  have lim := bound h ha
  have needed : (low a H).length ≤ (low a h).length :=
    Nat.le_of_mul_le_mul_right (by rw [← exact, ← matchA]; exact lim.1)
      (show 0 < 2*a-1 by omega)
  have rest : ∀ i ∈ high a H, weight i (high a h) = weight i (high a H) := by
    intro i hi
    have m := (List.mem_filter.mp hi).1
    have l := small i m
    have := same i m
    have := remove_low l h
    have := remove_low l H
    omega
  have smaller : (high a H).length < H.length := by
    have m : a ∈ low a H := by simp [low, mem]
    have := List.length_pos_of_mem m
    have := lengths a H
    omega
  have tail := recover (H := high a H) (h := high a h)
    (fun i hi => pos _ (List.mem_filter.mp hi).1) rest
  have L := lengths a h
  have R := lengths a H
  refine ⟨by omega, fun eq => ?_⟩
  have first : low a h = low a H := by
    have leq : (low a h).length = (low a H).length := by omega
    have hh : low a h = List.replicate (low a H).length a :=
      List.eq_replicate_iff.mpr ⟨leq, lim.2 (by rw [leq, matchA, exact])⟩
    rw [hh, eq_comm]
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl, ?_⟩
    intro i hi
    have m : i ∈ H ∧ i ≤ a := by simpa [low] using hi
    exact Nat.le_antisymm m.2 (small _ m.1)
  exact (partition a h).symm.trans
    (((List.Perm.of_eq first).append (tail.2 (by omega))).trans (partition a H))
termination_by H.length

private theorem same_sum {h H : List Nat} (perm : h.Perm H) : h.sum = H.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ e f => exact e.trans f

private theorem early {k i : Nat} {v : List Nat} (le : i+v.sum ≤ k) :
    lower k i v = 0 := by
  apply (lower_zero k i v).mpr
  intro x hx
  have := cost_le hx
  omega

/-- With the budget fixed, the observed defect counts all raises,
    their cumulative ended weight, and the repeat correction. -/
private theorem comparison {k i : Nat} {H V h v : List Nat}
    (fit : H.sum+V.sum ≤ k) (ph : ∀ x ∈ H, 0 < x)
    (cost : h.sum+v.sum = H.sum+V.sum) (pos : ∀ x ∈ h, 0 < x)
    (earlyX : i+V.sum ≤ k) (eq : offset k h v i = offset k H V i) :
    weight i h + h.length + lower k i v = weight i H + H.length := by
  have one := offset_identity (h := h) (v := v) (k := k) (i := i) (by omega) (by omega)
  have two := offset_identity fit (i := i) (by omega)
  have := balance i ph
  have := balance i pos
  have := early earlyX
  omega

/-- One raise needs a special first probe when the budget is full.
    Probe just before and at its end. -/
private theorem single {k a : Nat} {V h v : List Nat}
    (fit : [a].sum+V.sum ≤ k) (ha : 0 < a)
    (cost : h.sum+v.sum = [a].sum+V.sum) (pos : ∀ x ∈ h, 0 < x)
    (agree : ∀ i ∈ [a-1,a], offset k h v i = offset k [a] V i) :
    h.Perm [a] ∧ v.sum = V.sum := by
  have le : a+V.sum ≤ k := by simpa using fit
  have first := comparison (i := a-1) fit (by simp [ha]) cost pos (by omega) (agree _ (by simp))
  have second := comparison fit (by simp [ha]) cost pos le (agree _ (by simp))
  simp [weight, show ¬ a ≤ a-1 by omega] at first
  simp [weight] at second
  have len : h.length ≤ 1 := by omega
  cases h with
  | nil =>
    simp only [List.sum_nil, List.sum_cons] at cost
    have even (v : List Nat) : ∃ m, lower k (a-1) v = 2*m := by
      induction v with
      | nil => exact ⟨0, rfl⟩
      | cons d v ih =>
        obtain ⟨m, hm⟩ := ih
        exact ⟨(a-1+d-k)+m, by rw [lower, hm, Nat.mul_add]⟩
    obtain ⟨m, hm⟩ := even v
    simp only [weight, List.length_nil] at first
    omega
  | cons b h =>
    have emp : h = [] := by simpa using len
    subst h
    simp only [List.sum_cons, List.sum_nil] at cost
    have hb : 0 < b := pos b (by simp)
    simp only [List.length_cons, List.length_nil, weight] at first second
    by_cases small : b ≤ a-1
    · rw [ite_eq_left small] at first
      omega
    · have zero := early (v := v) (k := k) (i := a) (by omega)
      split at second
      · exact ⟨List.Perm.of_eq (by simp; omega), by omega⟩
      · omega

private theorem no_lower {v : List Nat} {k i b : Nat} (hi : i ≤ b)
    (zero : copies k b v = 0) : lower k i v = 0 := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [copies] at zero
    split at zero
    · omega
    · rw [lower, ih (by omega)]
      omega

private theorem strict {H : List Nat} (pos : ∀ x ∈ H, 0 < x)
    (many : 2 ≤ H.length) {b : Nat} (mem : b ∈ H) : b < H.sum := by
  have perm := List.perm_cons_erase mem
  have len := perm.length_eq
  rw [same_sum perm]
  have small : 0 < (H.erase b).sum := by
    have ne : H.erase b ≠ [] := by
      intro eq
      rw [eq] at len
      simp at len
      omega
    have m := List.min_mem ne
    exact Nat.lt_of_lt_of_le (pos _ (perm.mem_iff.mpr (List.mem_cons_of_mem _ m))) (cost_le m)
  rw [List.sum_cons]
  omega

private theorem initial {k : Nat} {H V h v : List Nat}
    (fit : H.sum+V.sum ≤ k) (ph : ∀ x ∈ H, 0 < x)
    (cost : h.sum+v.sum = H.sum+V.sum) (pos : ∀ x ∈ h, 0 < x)
    (eq : offset k h v 0 = offset k H V 0) :
    h.length = H.length := by
  have cmp := comparison fit ph cost pos (i := 0) (by omega) eq
  rw [start ph, start pos, early (by omega)] at cmp
  omega

/-- When there are at least two raises, the last cut is strictly before
    any repeat boundary. Its reading forces this for the rival too. -/
private theorem multiple {k : Nat} {H V h v : List Nat}
    (fit : H.sum+V.sum ≤ k) (ph : ∀ x ∈ H, 0 < x) (many : 2 ≤ H.length)
    (cost : h.sum+v.sum = H.sum+V.sum) (pos : ∀ x ∈ h, 0 < x)
    (agree : ∀ i ∈ 0 :: H, offset k h v i = offset k H V i) :
    h.Perm H ∧ v.sum = V.sum := by
  have ne : H ≠ [] := by intro eq; simp [eq] at many
  let b := H.max ne
  have mem : b ∈ H := List.max_mem ne
  have max : ∀ i ∈ H, i ≤ b := fun _ hi => List.le_max_of_mem hi
  have le : b+V.sum < k := by have := strict ph many mem; omega
  have zero : copies k b v = 0 := by
    apply PairedOffsets.no_shift (s := V.sum) (h := h) (by omega) le
    rw [agree b (by simp [mem])]
    have id := offset_identity fit (i := b) (by omega)
    rw [(upper_zero b H).mpr max, early (by omega)] at id
    omega
  have len := initial fit ph cost pos (agree _ (by simp))
  have same : ∀ i ∈ H, weight i h = weight i H := by
    intro i hi
    have ib := max i hi
    have eq := comparison fit ph cost pos (i := i) (by omega) (agree i (by simp [hi]))
    rw [no_lower ib zero] at eq
    omega
  have perm := (recover ph same).2 len
  exact ⟨perm, by have := same_sum perm; omega⟩

/-- Choose one more reading than the number of raises. The readings
    identify all raises up to permutation and the total repeat cost.
    The rival need not have the same number of either type of cost. -/
theorem samples {k : Nat} {H V : List Nat}
    (fit : H.sum+V.sum ≤ k) (ph : ∀ x ∈ H, 0 < x) :
    ∃ xs : List Nat, xs.length ≤ H.length + 1 ∧ (∀ i ∈ xs, i ≤ k) ∧
      ∀ h v : List Nat, h.sum+v.sum = H.sum+V.sum → (∀ x ∈ h, 0 < x) →
        (∀ i ∈ xs, offset k h v i = offset k H V i) → h.Perm H ∧ v.sum = V.sum := by
  by_cases many : 2 ≤ H.length
  · refine ⟨0 :: H, by simp, ?_, fun _ _ h p e => multiple fit ph many h p e⟩
    rw [List.forall_mem_cons]
    exact ⟨Nat.zero_le _, fun _ m => Nat.le_trans (cost_le m) (by omega)⟩
  cases H with
  | nil =>
    refine ⟨[0], by simp, by simp, ?_⟩
    intro h v cost pos agree
    have len := initial fit ph cost pos (agree 0 (by simp))
    have emp : h = [] := by simpa using len
    subst h
    exact ⟨.nil, by simpa using cost⟩
  | cons a H =>
    have emp : H = [] := by simpa using many
    subst H
    have ak : a ≤ k := by simp at fit; omega
    exact ⟨[a-1,a], by simp, by simp; omega,
      fun _ _ cost pos agree => single fit (ph _ (by simp)) cost pos agree⟩

end PrimeGeometry.Squares.ReadingRaises
