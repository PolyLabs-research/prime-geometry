import ReadingSharp

/-!
# Two readings identify arbitrarily many unit costs

For the target consisting entirely of unit raises and unit repeats,
positions 0 and k−1 count the two lists. Their lengths exhaust the
budget, forcing every rival cost to be one. With at least two units
on either side, merging two of them gives two disjoint tests.
-/

namespace PrimeGeometry.Squares.ReadingOnes

open ReadingSharp (Identifies)

abbrev ones (n : Nat) := List.replicate n (1 : Nat)

private theorem len_le {l : List Nat} (p : ∀ x ∈ l, 0 < x) :
    l.length ≤ l.sum ∧ (l.length = l.sum → ∀ x ∈ l, x = 1) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.forall_mem_cons] at p
    obtain ⟨le,eq⟩ := ih p.2
    rw [List.length_cons,List.sum_cons,List.forall_mem_cons]
    exact ⟨by omega, fun total => ⟨by omega, eq (by omega)⟩⟩

private theorem start {k : Nat} {h v : List Nat} (fit : h.sum+v.sum ≤ k)
    (p : ∀ x ∈ h, 0 < x) :
    offset k h v 0 + h.length = k^2 + 2*(h.sum+v.sum) := by
  have first (l : List Nat) (pos : ∀ x ∈ l, 0 < x) :
      upper 0 l + l.length = 2*l.sum := by
    induction l with
    | nil => rfl
    | cons a t ih =>
      rw [List.forall_mem_cons] at pos
      have := ih pos.2
      rw [upper, ite_eq_left pos.1,List.length_cons,List.sum_cons]
      omega
  have no : lower k 0 v = 0 := (lower_zero k 0 v).mpr (by
    intro d md
    have := cost_le md
    omega)
  have eq := offset_identity fit (i := 0) (by omega)
  have := first h p
  simp only [no, Nat.zero_pow (by decide : 0 < 2)] at eq
  omega

private theorem finish {k : Nat} {h v : List Nat} (fit : h.sum+v.sum ≤ k)
    (ph : ∀ x ∈ h, 0 < x) (pv : ∀ x ∈ v, 0 < x) (many : 2 ≤ h.length) :
    offset k h v (k-1) + (k-1)^2 = k^2 + 2*v.length := by
  have hk : 2 ≤ k := by have := (len_le ph).1; omega
  have last : lower k (k-1) v + 2*v.length = 2*v.sum := by
    clear fit
    induction v with
    | nil => rfl
    | cons a t ih =>
      rw [List.forall_mem_cons] at pv
      have := ih pv.2
      rw [lower,List.length_cons,List.sum_cons]
      omega
  have no : upper (k-1) h = 0 := by
    apply (upper_zero _ _).mpr
    intro x mx
    have perm := List.perm_cons_erase mx
    have e := perm.sum_nat
    have n := perm.length_eq
    rw [List.sum_cons] at e
    rw [List.length_cons] at n
    have := (len_le (l := h.erase x) (fun a m => ph a (List.mem_of_mem_erase m))).1
    omega
  have eq := offset_identity fit (i := k-1) (by omega)
  omega

/-- The two counts force saturation of the total budget. -/
theorem sufficient {k h v : Nat} (large : 2 ≤ h) (fit : h+v ≤ k) :
    Identifies k (ones h) (ones v) [0,k-1] := by
  refine ⟨by simp, ?_⟩
  intro H V cost ph pv agree
  have x : ∀ a ∈ ones h, 0 < a := by simp [ones]
  have y : ∀ a ∈ ones v, 0 < a := by simp [ones]
  have ha : (ones h).length = h := by simp [ones]
  have va : (ones v).length = v := by simp [ones]
  have bound : (ones h).sum + (ones v).sum ≤ k := by simpa [ones] using fit
  have budget : H.sum+V.sum ≤ k := by omega
  have f := start budget ph
  have g := start bound x
  rw [agree 0 (by simp)] at f
  have count : H.length = h := by omega
  have a := finish budget ph pv (by omega)
  have b := finish bound x y (by omega)
  rw [agree (k-1) (by simp)] at a
  obtain ⟨leH, eqH⟩ := len_le ph
  obtain ⟨leV, eqV⟩ := len_le pv
  simp [ones] at cost
  exact ⟨List.Perm.of_eq (List.eq_replicate_iff.mpr ⟨count, eqH (by omega)⟩),
    List.Perm.of_eq (List.eq_replicate_iff.mpr ⟨by omega, eqV (by omega)⟩)⟩

/-- A rival merging two unit raises agrees everywhere except at 0 and 1. -/
theorem early {k : Nat} {H V xs : List Nat} (ph : ∀ a ∈ H, 0 < a)
    (pv : ∀ a ∈ V, 0 < a) (fit : (1::1::H).sum + V.sum ≤ k)
    (id : Identifies k (1::1::H) V xs) : ∃ i ∈ xs, i < 2 := by
  apply Classical.byContradiction
  intro miss
  have budget : (2::H).sum + V.sum ≤ k := by simp only [List.sum_cons] at fit ⊢; omega
  have p := id.2 (2::H) V (by simp; omega) (by simp; exact ph) pv (by
    intro i mi
    have hi := id.1 i mi
    have large : ¬ i < 2 := fun h => miss ⟨i,mi,h⟩
    have x := offset_identity fit hi
    have y := offset_identity budget hi
    simp only [upper, ite_eq_right large, ite_eq_right (show ¬ i < 1 by omega)] at x y
    omega)
  have := p.1.length_eq
  simp at this

/-- Merging two unit repeats changes only the penultimate offset. -/
theorem late {k : Nat} {H V xs : List Nat} (ph : ∀ a ∈ H, 0 < a)
    (pv : ∀ a ∈ V, 0 < a) (fit : H.sum + (1::1::V).sum ≤ k)
    (id : Identifies k H (1::1::V) xs) : k-1 ∈ xs := by
  apply Classical.byContradiction
  intro miss
  have budget : H.sum + (2::V).sum ≤ k := by simp only [List.sum_cons] at fit ⊢; omega
  have p := id.2 H (2::V) (by simp; omega) ph (by simp; exact pv) (by
    intro i mi
    have hi := id.1 i mi
    have ne : i ≠ k-1 := by intro eq; exact miss (eq ▸ mi)
    have x := offset_identity fit hi
    have y := offset_identity budget hi
    simp only [lower, List.sum_cons] at x y
    omega)
  have := p.2.length_eq
  simp at this

private theorem split {n : Nat} (big : 2 ≤ n) :
    ones n = 1 :: 1 :: ones (n-2) := by
  have e : n = n-2+2 := by omega
  change List.replicate n (1 : Nat) = _
  conv => lhs; rw [e]
  simp [ones, List.replicate_succ]

/-- With at least two raises and two repeats, no single position suffices. -/
theorem necessary {k h v : Nat} {xs : List Nat} (hh : 2 ≤ h) (vv : 2 ≤ v)
    (fit : h+v ≤ k) (id : Identifies k (ones h) (ones v) xs) :
    2 ≤ xs.length := by
  have p (n : Nat) : ∀ a ∈ ones n, 0 < a := by simp [ones]
  have bound : (ones h).sum + (ones v).sum ≤ k := by simpa [ones] using fit
  obtain ⟨i, im, le⟩ := early (p (h-2)) (p v) (k := k) (xs := xs)
    (by rw [← split hh]; exact bound) (by rw [← split hh]; exact id)
  have last := late (p h) (p (v-2)) (k := k) (xs := xs)
    (by rw [← split vv]; exact bound) (by rw [← split vv]; exact id)
  have nd : [i,k-1].Nodup := by simp; omega
  exact nd.length_le_of_subset (by simp [List.cons_subset, im, last])

end PrimeGeometry.Squares.ReadingOnes
