import SquareOffsets

/-!
# Keeping marked offsets when the cost lists are compressed

A cut at q separates costs at most q from larger costs. The lower
group only needs its sum, the upper group needs its count as well.
See SPARSE.md for the choice of cuts and the period argument.
-/

namespace PrimeGeometry.Squares.Sparse

def balanced (n S : Nat) :=
  List.replicate (n-S%n) (S/n) ++ List.replicate (S%n) (S/n+1)

/-- Two consecutive values suffice inside any closed interval of costs. -/
theorem balance {n S lo hi : Nat} (pos : 0 < n) (low : lo*n ≤ S) (high : S ≤ hi*n) :
    (balanced n S).length = n ∧ (balanced n S).sum = S ∧
    ∀ x ∈ balanced n S, lo ≤ x ∧ x ≤ hi ∧ (x = S/n ∨ x = S/n+1) := by
  have lt := Nat.mod_lt S pos
  have eq := Nat.div_add_mod S n
  have l := (Nat.le_div_iff_mul_le pos).mpr low
  have u := Nat.div_le_of_le_mul (show S ≤ n*hi by rw [Nat.mul_comm]; exact high)
  have edge : S/n = hi → S%n = 0 := by
    intro e
    rw [e, Nat.mul_comm] at eq
    omega
  simp only [balanced,List.length_append,List.length_replicate,List.sum_append,
    List.sum_replicate_nat,Nat.sub_mul,Nat.mul_add,Nat.mul_one]
  have cap := Nat.mul_le_mul_right (S/n) (Nat.le_of_lt lt)
  refine ⟨by omega, by omega, ?_⟩
  intro x hx
  simp only [List.mem_append,List.mem_replicate] at hx
  omega

/-- A certificate can combine bins, provided they respect this cut. -/
inductive Match (q : Nat) : List Nat → List Nat → Prop
  | low {u v} (a : ∀ x ∈ u, x ≤ q) (b : ∀ x ∈ v, x ≤ q)
      (sum : u.sum = v.sum) : Match q u v
  | high {u v} (a : ∀ x ∈ u, q < x) (b : ∀ x ∈ v, q < x)
      (sum : u.sum = v.sum) (len : u.length = v.length) : Match q u v
  | join {u v s t} (left : Match q u v) (right : Match q s t) :
      Match q (u++s) (v++t)

private theorem low_raises {q : Nat} {u : List Nat} (a : ∀ x ∈ u, x ≤ q) :
    raises q u = 0 := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.forall_mem_cons] at a
    simp [raises,Nat.not_lt.mpr a.1,ih a.2]

private theorem above {q : Nat} {u : List Nat} (a : ∀ x ∈ u, q < x) :
    raises q u = u.length ∧ upper q u + u.length = 2*u.sum := by
  induction u with
  | nil => simp [upper,raises]
  | cons x u ih =>
    rw [List.forall_mem_cons] at a
    obtain ⟨r,h⟩ := ih a.2
    simp only [raises,upper,ite_eq_left a.1,List.length_cons,List.sum_cons]
    omega

private theorem append_values (q : Nat) (u v : List Nat) :
    raises q (u++v) = raises q u + raises q v ∧ upper q (u++v) = upper q u + upper q v := by
  induction u with
  | nil => simp [raises,upper]
  | cons x u ih =>
    simp only [List.cons_append,raises,upper,ih.1,ih.2,Nat.add_assoc]
    exact ⟨trivial,trivial⟩

theorem Match.values {q : Nat} {u v : List Nat} (m : Match q u v) :
    u.sum = v.sum ∧ raises q u = raises q v ∧ upper q u = upper q v := by
  induction m with
  | low a b eq =>
    exact ⟨eq, (low_raises a).trans (low_raises b).symm,
      ((upper_zero _ _).mpr a).trans ((upper_zero _ _).mpr b).symm⟩
  | high a b eq len =>
    have := above a
    have := above b
    omega
  | @join u v s t _ _ ih jh =>
    have := append_values q u s
    have := append_values q v t
    rw [List.sum_append,List.sum_append]
    omega

private theorem correction {k i : Nat} (hi : i ≤ k) (v : List Nat) :
    lower k i v + 2*(k-i)*raises (k-i) v = upper (k-i) v + raises (k-i) v := by
  induction v with
  | nil => simp [lower,upper,raises]
  | cons d v ih =>
    simp only [lower,upper,raises,Nat.mul_add]
    split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

theorem Match.bottom {k i : Nat} {v w : List Nat} (hi : i ≤ k) (m : Match (k-i) v w) :
    lower k i v = lower k i w := by
  have h := correction hi v
  rw [m.values.2.1, m.values.2.2] at h
  have := correction hi w
  omega

private theorem count (k i : Nat) (hi : i < k) (v : List Nat) :
    copies k i v = raises (k-(i+1)) v := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    simp only [copies,raises,ih]
    split <;> split <;> omega

theorem Match.step {k i : Nat} {v w : List Nat} (hi : i < k) (m : Match (k-(i+1)) v w) :
    copies k i v = copies k i w ∧ lower k i v = lower k i w := by
  have c : copies k i v = copies k i w := by
    rw [count k i hi v, count k i hi w, m.values.2.1]
  have b := Match.bottom (show i+1 ≤ k by omega) m
  rw [lower_step, lower_step] at b
  omega

/-- Preserve an actual offset and the corresponding partition size. -/
theorem keep {k i : Nat} {h h' v v' : List Nat} (hi : i ≤ k)
    (cost : h.sum+v.sum ≤ k) (hm : Match i h h')
    (vm : Match (k-i) v v' ∨ (i < k ∧ Match (k-(i+1)) v v')) :
    offset k h v i = offset k h' v' i ∧ size k h i = size k h' i := by
  have hv := hm.values
  have pair : v.sum = v'.sum ∧ lower k i v = lower k i v' := by
    rcases vm with m|⟨lt,m⟩
    · exact ⟨m.values.1, Match.bottom hi m⟩
    · exact ⟨m.values.1, (Match.step lt m).2⟩
  have old := offset_identity cost hi
  have new := offset_identity (h := h') (v := v') (by omega) hi
  unfold size
  omega

/-- Both endpoints and the actual size gap at the marked step. -/
theorem keep_pair {k j : Nat} {h h' v v' : List Nat} (hj : j < k)
    (cost : h.sum+v.sum ≤ k) (a : Match j h h') (b : Match (j+1) h h')
    (m : Match (k-(j+1)) v v') :
    offset k h v j = offset k h' v' j ∧
    offset k h v (j+1) = offset k h' v' (j+1) ∧
    size k h j - size k h (j+1) = size k h' j - size k h' (j+1) := by
  have first := keep (Nat.le_of_lt hj) cost a (Or.inr ⟨hj,m⟩)
  have last := keep (show j+1 ≤ k by omega) cost b (Or.inl m)
  omega

/-- A marked interior position also keeps both incident multipliers. -/
theorem keep_point {k i : Nat} {h h' v v' : List Nat} (lo : 0 < i) (hi : i < k)
    (cost : h.sum+v.sum ≤ k) (hm : Match i h h')
    (m : Match (k-i) v v') (n : Match (k-(i+1)) v v') :
    offset k h v i = offset k h' v' i ∧
    copies k (i-1) v = copies k (i-1) v' ∧ copies k i v = copies k i v' := by
  have b : Match (k-(i-1+1)) v v' := by rw [Nat.sub_add_cancel lo]; exact m
  exact ⟨(keep (Nat.le_of_lt hi) cost hm (Or.inl m)).1,
    (Match.step (show i-1 < k by omega) b).1, (Match.step hi n).1⟩

/-- The common contribution S can change under compression. If both
    slots are occupied, preserving h (the number of other hits) and the
    two remote savings preserves the comparison at the actual offsets. -/
theorem occupied {S S' h l A B : Nat}
    (old1 : A ≤ S+h) (old2 : B ≤ S+l)
    (new1 : A ≤ S'+h) (new2 : B ≤ S'+l) :
    S+h-A = S+l-B ↔ S'+h-A = S'+l-B := by omega

/-- At the first child level beyond the offset bound, h=l=0. -/
theorem distinct_savings {S A B : Nat} (a : A ≤ S) (b : B ≤ S) (ne : A ≠ B) :
    S-A ≠ S-B := by omega

/-- One child is empty. Keeping one maximum omission there gives
    H' ≥ H. Here f is the depth of the common parent. -/
theorem empty_single {S S' f A H H' : Nat} (old : H ≤ S) (new : H' ≤ S')
    (gain : S-H < S-(f+A)) (kept : H ≤ H') :
    S'-H' < S'-(f+A) := by omega

/-- For two or more hits, one additional hit already suffices. -/
theorem empty_pair {S f A H h : Nat} (cap : H ≤ S) (remote : f+A ≤ H) (hit : 0 < h) :
    S-H < S+h-(f+A) := by omega

/-- Holding consecutive endpoints fixes a missing value, even if all
    other offsets have changed. -/
theorem guard {x : Nat → Nat} (mono : ∀ i j, i ≤ j → x j ≤ x i)
    {w j : Nat} (before : w < x j) (after : x (j+1) < w) (i : Nat) :
    x i ≠ w := by
  by_cases left : i ≤ j
  · have := mono i j left
    omega
  have := mono (j+1) i (by omega)
  omega

/-- At most one possible value for a residue in a short end interval. -/
theorem unique_in_band {lo hi a b P : Nat} (width : hi < lo+P)
    (al : lo ≤ a) (ah : a ≤ hi) (bl : lo ≤ b) (bh : b ≤ hi)
    (same : a%P = b%P) : a = b := by
  have x := Nat.mod_add_div a P
  have y := Nat.mod_add_div b P
  by_cases lt : a/P < b/P
  · have := Nat.mul_le_mul_left P (show a/P + 1 ≤ b/P by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  by_cases gt : b/P < a/P
  · have := Nat.mul_le_mul_left P (show b/P + 1 ≤ a/P by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  rw [show a/P = b/P by omega] at x
  omega

end PrimeGeometry.Squares.Sparse
