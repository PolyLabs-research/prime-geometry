import SquareOffsets

/-!
# Recovering the repeat list from late offsets

Suppose the two total costs are known. Reading at a cap of one
counts the repeats. For each adjacent pair x ≤ y in sorted order,
read at cap x+1 if x < y, or cap x if x = y. Equal caps may be reused.
The rival need not be given in sorted order.
-/

namespace PrimeGeometry.Squares.ReadingRepeats

private def cuts : List Nat → List Nat
  | x :: y :: zs => (if x < y then x+1 else x) :: cuts (y :: zs)
  | _ => []

private theorem cuts_length (v : List Nat) :
    (cuts v).length = v.length - 1 := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    cases v with
    | nil => rfl
    | cons y zs => rw [cuts, List.length_cons, ih]; simp

private theorem cuts_limit {j : Nat} {v : List Nat}
    (mem : j ∈ cuts v) : j ≤ v.sum := by
  induction v with
  | nil => simp [cuts] at mem
  | cons x v ih =>
    cases v with
    | nil => simp [cuts] at mem
    | cons y zs =>
      rw [cuts, List.mem_cons] at mem
      rw [List.sum_cons]
      rcases mem with h | h
      · rw [List.sum_cons]; split at h <;> omega
      · have := ih h; omega

private def deficit (j : Nat) (v : List Nat) := (v.map (fun x => j-x)).sum

private theorem deficit_cons (j x : Nat) (v : List Nat) :
    deficit j (x :: v) = j-x + deficit j v := by
  simp [deficit]

private theorem deficit_zero {j : Nat} {v : List Nat} (le : ∀ x ∈ v, j ≤ x) :
    deficit j v = 0 := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [List.forall_mem_cons] at le
    rw [deficit_cons, ih le.2]
    omega

private theorem deficit_perm {u v : List Nat} (p : u.Perm v) (j : Nat) :
    deficit j u = deficit j v := (p.map _).sum_nat

private theorem deficit_lower {k j : Nat} (hj : j ≤ k) (v : List Nat) :
    lower k (k-j) v + 2*(v.length*j) = 2*v.sum + 2*deficit j v := by
  induction v with
  | nil => simp [lower,deficit]
  | cons x v ih =>
    rw [lower, List.sum_cons, deficit_cons, List.length_cons, Nat.succ_mul v.length j]
    omega

/-- If x+1 was never chosen, the entire remaining target is constant. -/
private theorem flat {x : Nat} {xs : List Nat}
    (ord : List.Pairwise (· ≤ ·) (x :: xs))
    (absent : x+1 ∉ cuts (x :: xs)) : ∀ z ∈ xs, z = x := by
  induction xs with
  | nil => simp
  | cons y zs ih =>
    obtain ⟨h, sorted⟩ := List.pairwise_cons.mp ord
    have xy := h y (by simp)
    rw [cuts, List.mem_cons, not_or] at absent
    have eq : y = x := by
      by_cases lt : x < y
      · exact (absent.1 (ite_eq_left lt).symm).elim
      · omega
    subst y
    exact List.forall_mem_cons.mpr ⟨rfl, ih sorted absent.2⟩

private theorem sum_bound {x : Nat} {v : List Nat}
    (le : ∀ z ∈ v, x ≤ z) : v.length*x ≤ v.sum := by
  induction v with
  | nil => simp
  | cons y ys ih =>
    rw [List.forall_mem_cons] at le
    have := ih le.2
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem sum_const {x : Nat} {v : List Nat}
    (eq : ∀ z ∈ v, z = x) : v.sum = v.length*x := by
  induction v with
  | nil => simp
  | cons y ys ih =>
    rw [List.forall_mem_cons] at eq
    have := ih eq.2
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem heads {x z : Nat} {xs zs : List Nat}
    (ord : List.Pairwise (· ≤ ·) (x :: xs))
    (other : List.Pairwise (· ≤ ·) (z :: zs))
    (len : zs.length = xs.length)
    (sum : z+zs.sum = x+xs.sum)
    (agree : ∀ j ∈ cuts (x :: xs), deficit j (z :: zs) = deficit j (x :: xs)) :
    z = x := by
  have tail := (List.pairwise_cons.mp other).1
  apply Nat.le_antisymm
  · by_cases used : x+1 ∈ cuts (x :: xs)
    · apply Classical.byContradiction
      intro gt
      have lo : ∀ d ∈ z :: zs, x+1 ≤ d := by
        exact List.forall_mem_cons.mpr ⟨by omega, fun d hd => by have := tail d hd; omega⟩
      have eq := agree _ used
      rw [deficit_zero lo,deficit_cons] at eq
      omega
    · have h := sum_const (flat ord used)
      have lo := sum_bound (x := x) (v := zs)
      apply Classical.byContradiction
      intro gt
      have := lo (fun d hd => by have := tail d hd; omega)
      rw [len] at this
      omega
  · cases xs with
    | nil =>
      have : zs = [] := List.length_eq_zero_iff.mp len
      subst zs
      omega
    | cons y ys =>
      have head := (List.pairwise_cons.mp ord).1
      have yd := (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1
      let j := if x < y then x+1 else x
      have jx : x ≤ j := by unfold j; split <;> omega
      have jy : j ≤ y := by
        have := head y (by simp)
        unfold j
        split <;> omega
      have zero : deficit j (y :: ys) = 0 := by
        apply deficit_zero
        exact List.forall_mem_cons.mpr ⟨jy, fun d hd => by have := yd d hd; omega⟩
      have eq := agree j (by rw [cuts]; exact List.mem_cons_self)
      rw [deficit_cons,deficit_cons,zero] at eq
      omega

private theorem recover {V v : List Nat} (ord : V.Pairwise (· ≤ ·))
    (other : v.Pairwise (· ≤ ·)) (len : v.length = V.length) (sum : v.sum = V.sum)
    (agree : ∀ j ∈ cuts V, deficit j v = deficit j V) :
    v = V := by
  induction V generalizing v with
  | nil => exact List.length_eq_zero_iff.mp len
  | cons x xs ih =>
    cases v with
    | nil => simp at len
    | cons z zs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      rw [List.sum_cons, List.sum_cons] at sum
      have e := heads ord other len sum agree
      subst z
      have tail : ∀ j ∈ cuts xs, deficit j zs = deficit j xs := by
        intro j mem
        have hit : j ∈ cuts (x :: xs) := by
          cases xs with
          | nil => simp [cuts] at mem
          | cons y ys => rw [cuts]; exact List.mem_cons_of_mem _ mem
        have eq := agree _ hit
        rw [deficit_cons,deficit_cons] at eq
        omega
      rw [ih (List.pairwise_cons.mp ord).2 (List.pairwise_cons.mp other).2 len (by omega) tail]


private theorem sort (v : List Nat) :
    ∃ w, List.Perm v w ∧ w.Pairwise (· ≤ ·) := by
  let le := fun x y : Nat => decide (x ≤ y)
  refine ⟨v.mergeSort le, (List.mergeSort_perm _ _).symm, ?_⟩
  have t : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp [le]
    omega
  have u : ∀ a b, (le a b || le b a) = true := by
    simp [le]
    omega
  simpa [le] using List.pairwise_mergeSort t u v

private theorem lower_eq {k j : Nat} {H V h v : List Nat}
    (fit : H.sum+V.sum ≤ k) (hs : h.sum = H.sum) (vs : v.sum = V.sum)
    (bound : j ≤ V.sum)
    (eq : offset k h v (k-j) = offset k H V (k-j)) :
    lower k (k-j) v = lower k (k-j) V := by
  have zero (l : List Nat) (cost : l.sum = H.sum) : upper (k-j) l = 0 := by
    apply (upper_zero _ _).mpr
    intro x hx
    have := cost_le hx
    omega
  have a := offset_identity fit (i := k-j) (by omega)
  have b := offset_identity (h := h) (v := v) (k := k) (i := k-j) (by omega) (by omega)
  rw [zero H rfl] at a
  rw [zero h hs,eq] at b
  omega

/-- With both cost totals known, at most one late reading per repeat
    identifies the entire repeat list up to permutation. -/
theorem samples {k : Nat} {H V : List Nat} (fit : H.sum+V.sum ≤ k)
    (pv : ∀ x ∈ V, 0 < x) :
    ∃ xs : List Nat, xs.length ≤ V.length ∧ (∀ i ∈ xs, i ≤ k) ∧
      ∀ h v : List Nat, h.sum = H.sum → v.sum = V.sum →
        (∀ x ∈ v, 0 < x) →
        (∀ i ∈ xs, offset k h v i = offset k H V i) → v.Perm V := by
  by_cases empty : V = []
  · subst V
    refine ⟨[], by simp, by simp, ?_⟩
    intro h v _ vs pos _
    cases v with
    | nil => exact List.Perm.nil
    | cons y ys =>
      have := pos y (by simp)
      simp only [List.sum_cons,List.sum_nil] at vs
      omega
  obtain ⟨U,perm,ord⟩ := sort V
  have length := perm.length_eq
  have sum := perm.sum_nat
  have one : 1 ≤ V.sum := by
    cases V with
    | nil => contradiction
    | cons x xs =>
      have := pv x (by simp)
      rw [List.sum_cons]
      omega
  have nz : V.length ≠ 0 := fun e => empty (List.length_eq_zero_iff.mp e)
  refine ⟨(1 :: cuts U).map (fun j => k-j), ?_, ?_, ?_⟩
  · rw [List.length_map,List.length_cons,cuts_length]
    omega
  · intro i mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    omega
  intro h v hs vs pos agree
  have eq (j : Nat) (mem : j ∈ 1 :: cuts U) (le : j ≤ V.sum) :
      lower k (k-j) v = lower k (k-j) V :=
    lower_eq fit hs vs le (agree _ (List.mem_map.mpr ⟨j,mem,rfl⟩))
  have len : v.length = V.length := by
    have e := eq 1 List.mem_cons_self one
    have a := deficit_lower (k := k) (j := 1) (by omega) v
    have b := deficit_lower (k := k) (j := 1) (by omega) V
    rw [Nat.mul_one,deficit_zero pos] at a
    rw [Nat.mul_one,deficit_zero pv] at b
    omega
  obtain ⟨w,pw,other⟩ := sort v
  have same : w = U := by
    apply recover ord other (by rw [← pw.length_eq, len, length]) (by rw [← pw.sum_nat,vs,sum])
    intro j mem
    rw [← deficit_perm pw, ← deficit_perm perm]
    have le := cuts_limit mem
    have e := eq j (List.mem_cons_of_mem _ mem) (by omega)
    have a := deficit_lower (k := k) (j := j) (by omega) v
    have b := deficit_lower (k := k) (j := j) (by omega) V
    rw [len] at a
    omega
  subst w
  exact pw.trans perm.symm

end PrimeGeometry.Squares.ReadingRepeats
