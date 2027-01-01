import SquareOffsets

/-!
# One reading per raise when the repeat list is empty

Read just before each distinct size ends. For a tied group also
read at the endpoint. Descending from the largest size, these readings
force a matching raise in the rival. Cancel it and continue.
-/

namespace PrimeGeometry.Squares.ReadingPure

def positions : List Nat → List Nat
  | [] => []
  | b :: t => (if b ∈ t then b else b-1) :: positions t

private theorem length_eq (l : List Nat) : (positions l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [positions, ih]

private theorem before {b : Nat} {l : List Nat} (mem : b ∈ l) : b-1 ∈ positions l := by
  induction l with
  | nil => simp at mem
  | cons x t ih =>
    rw [positions]
    rcases List.mem_cons.mp mem with rfl | rest
    · by_cases m : b ∈ t
      · exact List.mem_cons_of_mem _ (ih m)
      · simp [m]
    · exact List.mem_cons_of_mem _ (ih rest)

private theorem bounded {k : Nat} {l : List Nat} (fit : l.sum ≤ k) :
    ∀ i ∈ positions l, i ≤ k := by
  induction l with
  | nil => simp [positions]
  | cons b t ih =>
    rw [List.sum_cons] at fit
    rw [positions, List.forall_mem_cons]
    exact ⟨by split <;> omega, ih (by omega)⟩

private theorem reorder {l m : List Nat} (p : l.Perm m) (i : Nat) :
    upper i l = upper i m := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [upper, ih]
  | swap x y l => simp only [upper]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem lower_even (k i : Nat) (v : List Nat) (hi : i ≤ k) :
    ∃ m, lower k i v = 2*m ∧ m ≤ v.sum ∧ (i < k → m = v.sum → v.sum = 0) := by
  induction v with
  | nil => exact ⟨0, by simp [lower]⟩
  | cons x l ih =>
    obtain ⟨m, eq, le, last⟩ := ih
    refine ⟨i+x-k+m, ?_⟩
    simp only [lower, List.sum_cons]
    omega

private theorem step {b : Nat} {l : List Nat} (pos : 0 < b) (absent : b ∉ l) :
    upper (b-1) l = upper b l ∧ (upper b l = 0 ∨ 2*b < upper b l) := by
  induction l with
  | nil => simp [upper]
  | cons x t ih =>
    simp only [List.mem_cons, not_or] at absent
    have := ih absent.2
    simp only [upper]
    split <;> split <;> omega

private theorem force {b k : Nat} {t h v : List Nat}
    (pos : 0 < b) (fit : (b::t).sum ≤ k) (maximal : ∀ a ∈ t, b ≥ a)
    (matchAt : ∀ i ∈ positions (b::t),
      upper i h + 2*v.sum = upper i (b::t) + lower k i v) :
    b ∈ h := by
  apply Classical.byContradiction
  intro absent
  have prior := matchAt (b-1) (before (by simp))
  simp only [upper, ite_eq_left (show b-1 < b by omega)] at prior
  have same := step pos absent
  rw [List.sum_cons] at fit
  obtain ⟨m, lo, le, _⟩ := lower_even k (b-1) v (by omega)
  by_cases mb : b ∈ t
  · have bound := cost_le mb
    have atEnd := matchAt b (by simp [positions, mb])
    have z : upper b (b::t) = 0 :=
      (upper_zero b _).mpr (by simp only [List.forall_mem_cons]; exact ⟨Nat.le_refl _, maximal⟩)
    obtain ⟨n, endEq, endLe, endSum⟩ := lower_even k b v (by omega)
    have := endSum (by omega)
    omega
  · have z : upper (b-1) t = 0 := by
      apply (upper_zero _ _).mpr
      intro x hx
      have := maximal x hx
      have ne : x ≠ b := by intro e; exact mb (e ▸ hx)
      omega
    omega

private theorem recover {H : List Nat} (k : Nat) (fit : H.sum ≤ k)
    (pos : ∀ x ∈ H, 0 < x) (ord : H.Pairwise (· ≥ ·))
    (h v : List Nat) (cost : h.sum+v.sum = H.sum)
    (ph : ∀ x ∈ h, 0 < x) (pv : ∀ x ∈ v, 0 < x)
    (matchAt : ∀ i ∈ positions H, upper i h + 2*v.sum = upper i H + lower k i v) :
    h.Perm H ∧ v.Perm [] := by
  induction H generalizing h with
  | nil =>
    cases h <;> cases v <;> simp_all
    all_goals omega
  | cons b t ih =>
    rw [List.forall_mem_cons] at pos
    rw [List.pairwise_cons] at ord
    have mem := force pos.1 fit ord.1 matchAt
    have perm := List.perm_cons_erase mem
    have eq := perm.sum_nat
    rw [List.sum_cons] at eq cost fit
    obtain ⟨tail, empty⟩ := ih (by omega) pos.2 ord.2 (h.erase b) (by omega)
      (fun x hx => ph x (List.mem_of_mem_erase hx)) (by
        intro i hi
        have test := matchAt i (show i ∈ positions (b::t) by simp [positions, hi])
        rw [reorder perm] at test
        simp only [upper] at test
        omega)
    exact ⟨perm.trans (tail.cons b), empty⟩

/-- With no repeats in the target, at most one reading per raise suffices.
    Rivals may still have repeats. -/
theorem samples {k : Nat} {H : List Nat} (fit : H.sum ≤ k) (pos : ∀ x ∈ H, 0 < x) :
    ∃ xs : List Nat, xs.length ≤ H.length ∧ (∀ i ∈ xs, i ≤ k) ∧
      ∀ h v : List Nat, h.sum+v.sum = H.sum → (∀ x ∈ h, 0 < x) → (∀ x ∈ v, 0 < x) →
        (∀ i ∈ xs, offset k h v i = offset k H [] i) → h.Perm H ∧ v.Perm [] := by
  let ge := fun x y : Nat => decide (x ≥ y)
  let l := H.mergeSort ge
  have p : l.Perm H := List.mergeSort_perm _ _
  have sorted : l.Pairwise (· ≥ ·) := by
    have t : ∀ a b c, ge a b = true → ge b c = true → ge a c = true := by
      simp [ge]
      omega
    have u : ∀ a b, (ge a b || ge b a) = true := by
      simp [ge]
      omega
    simpa [l, ge] using List.pairwise_mergeSort t u H
  have small : l.sum ≤ k := by rw [p.sum_nat]; exact fit
  refine ⟨positions l, by simp [length_eq, p.length_eq], bounded small, ?_⟩
  intro h v cost ph pv agree
  have eq : h.sum + v.sum = l.sum := cost.trans p.sum_nat.symm
  obtain ⟨raises, repeats⟩ := recover k small (fun x m => pos x (p.subset m)) sorted
      h v eq ph pv (by
        intro i m
        have hi := bounded small i m
        have lhs := offset_identity (k := k) (h := h) (v := v) (by omega) hi
        have rhs := offset_identity (k := k) (h := H) (v := []) (by simpa) hi
        rw [agree i m] at lhs
        simp only [lower, List.sum_nil] at rhs
        rw [reorder p]
        omega)
  exact ⟨raises.trans p, repeats⟩

end PrimeGeometry.Squares.ReadingPure
