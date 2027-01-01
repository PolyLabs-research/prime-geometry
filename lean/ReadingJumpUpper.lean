import ReadingSharp
import PairedOffsets

/-!
# Three readings for tied raises and consecutive repeats

For raises a,a and repeats b,b+1 the cap b+1 determines the repeat
total up to clipping. The final positive cap counts the repeats, and
the reading just before a separates the remaining possibilities when
the height has fewer than a−b−2 spare rows.
-/

namespace PrimeGeometry.Squares.ReadingJumpUpper

open ReadingSharp (Identifies)

variable {a b g k i : Nat} {h v : List Nat}

private theorem lower_even (k i : Nat) (v : List Nat) : ∃ n, lower k i v = 2*n := by
  induction v with
  | nil => exact ⟨0, rfl⟩
  | cons d t ih =>
    obtain ⟨n, eq⟩ := ih
    exact ⟨i+d-k+n, by rw [lower, eq, Nat.mul_add]⟩

/-- At most one raise can still be active. Its weight would be odd. -/
private theorem even_quiet (small : h.sum ≤ 2*i+1) (even : upper i h % 2 = 0) :
    upper i h = 0 := by
  induction h with
  | nil => rfl
  | cons x t ih =>
    rw [List.sum_cons] at small
    rw [upper] at even ⊢
    by_cases live : i < x
    · have rest := (upper_zero i t).mpr (fun _ m => by have := cost_le m; omega)
      rw [ite_eq_left live, rest] at even
      omega
    · rw [ite_eq_right live, Nat.zero_add] at even ⊢
      exact ih (by omega) even

/-- At cap b+1 the sum of all clipped repeat sizes equals 2b+1. -/
private theorem at_cap (cost : h.sum + v.sum = 2*a + 2*b + 1)
    (fit : 2*a + 2*b + 1 ≤ k) (cap : i+(b+1) = k)
    (same : offset k h v i = offset k [a,a] [b,b+1] i) :
    2*v.sum = 2*(2*b+1) + lower k i v := by
  have budget : [a,a].sum + [b,b+1].sum ≤ k := by simp; omega
  have tgt := offset_identity budget (i := i) (by omega)
  have rival := offset_identity (h := h) (v := v) (k := k) (i := i) (by omega) (by omega)
  rw [same] at rival
  have no := (upper_zero i [a,a]).mpr (by simp; omega)
  have full := (lower_zero k i [b,b+1]).mpr (by simp; omega)
  rw [no,full] at tgt
  simp only [List.sum_cons,List.sum_nil] at tgt
  obtain ⟨n, eq⟩ := lower_even k i v
  have quiet := even_quiet (h := h) (i := i) (by omega) (by omega)
  omega

/-- At position a−1 the shortfall from twice the total cost is two. -/
private theorem before_tie (cost : h.sum + v.sum = 2*a + 2*b + 1)
    (fit : 2*a + 2*b + 1 ≤ k) (ha : 2 ≤ a)
    (same : offset k h v (a-1) = offset k [a,a] [b,b+1] (a-1)) :
    2*h.sum + lower k (a-1) v = upper (a-1) h + 2 := by
  have budget : [a,a].sum + [b,b+1].sum ≤ k := by simp; omega
  have tgt := offset_identity budget (i := a-1) (by omega)
  have rival := offset_identity (h := h) (v := v) (k := k) (i := a-1) (by omega) (by omega)
  rw [same] at rival
  have full := (lower_zero k (a-1) [b,b+1]).mpr (by simp; omega)
  rw [full] at tgt
  simp only [List.sum_cons,List.sum_nil,upper,ite_eq_left (show a-1 < a by omega)] at tgt
  omega

private theorem length_bound (i : Nat) (ph : ∀ x ∈ h, 0 < x) :
    upper i h + h.length ≤ 2*h.sum := by
  induction h with
  | nil => simp [upper]
  | cons x t ih =>
    rw [List.forall_mem_cons] at ph
    have := ih ph.2
    rw [upper, List.length_cons, List.sum_cons]
    split <;> omega

/-- Two active raises must exhaust the allowed raise total. The only
    other possible raise lists are empty or a single unit. -/
private theorem raise_shape {n : Nat} (ph : ∀ x ∈ h, 0 < x)
    (small : h.sum ≤ 2*a) (eq : 2*h.sum + 2*n = upper (a-1) h + 2) :
    h = [a,a] ∨ h.sum ≤ 1 := by
  have len := length_bound (a-1) ph
  cases h with
  | nil => simp
  | cons x t =>
    cases t with
    | nil =>
      right
      simp only [List.sum_cons, List.sum_nil, upper] at eq ⊢
      split at eq <;> omega
    | cons y u =>
      have nil : u = [] := List.length_eq_zero_iff.mp (by
        simp only [List.length_cons] at len
        omega)
      subst u
      simp only [List.forall_mem_cons] at ph
      simp only [List.sum_cons, List.sum_nil, upper] at eq small
      have xy : x = a ∧ y = a := by split at eq <;> split at eq <;> omega
      exact .inl (by rw [xy.1,xy.2])

/-- If two repeats sum to 2b+1 after capping at b+1, the smaller
    repeat equals b and the larger one is at least b+1. -/
private theorem repeat_shape (len : v.length = 2) (cap : i+(b+1) = k)
    (eq : 2*v.sum = 2*(2*b+1) + lower k i v) :
    ∃ y, b+1 ≤ y ∧ v.Perm [b,y] ∧ ∀ j, lower k j v = lower k j [b,y] := by
  cases v with
  | nil => simp at len
  | cons u t =>
    obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp (by simpa using len)
    simp only [List.sum_cons,List.sum_nil,lower] at eq
    rcases Nat.le_or_ge u w with le | le
    · have : u = b := by omega
      subst u
      exact ⟨w,by omega,.refl _,fun _ => rfl⟩
    · have : w = b := by omega
      subst w
      exact ⟨u,by omega,.swap _ _ _,fun j => by simp only [lower]; omega⟩

/-- If at most one unit goes to raises, the excess has to go into
    the larger repeat. At a−1 too much of that repeat would be clipped. -/
private theorem exclude_short {y : Nat} (height : k = 2*a + 2*b + 1 + g)
    (gap : b+2+g < a) (cost : h.sum + [b,y].sum = 2*a + 2*b + 1)
    (short : h.sum ≤ 1) (eq : 2*h.sum + lower k (a-1) [b,y] = upper (a-1) h + 2) :
    False := by
  have quiet := (upper_zero (a-1) h).mpr (fun _ m => by have := cost_le m; omega)
  simp only [List.sum_cons,List.sum_nil] at cost
  simp only [lower,quiet] at eq
  omega

/-- Three explicit readings suffice when the spare height is below
    the transition. Rivals need not have two raises or two repeats. -/
theorem three_positions (ha : 2 ≤ a) (hb : 2 ≤ b)
    (height : k = 2*a + 2*b + 1 + g) (gap : b+2+g < a) :
    Identifies k [a,a] [b,b+1] [a-1,k-b-1,k-1] := by
  refine ⟨by simp; omega, ?_⟩
  intro h v total ph pv agree
  have fit : 2*a + 2*b + 1 ≤ k := by omega
  have cost : h.sum + v.sum = 2*a + 2*b + 1 := by
    simp only [List.sum_cons,List.sum_nil] at total
    omega
  have cap : k-b-1+(b+1) = k := by omega
  have middle := at_cap cost fit cap (agree _ (by simp))
  have first := before_tie cost fit ha (agree _ (by simp))
  have last := agree (k-1) (by simp)
  have budget : [a,a].sum + [b,b+1].sum ≤ k := by omega
  have ok : h.sum + v.sum ≤ k := by omega
  rw [PairedOffsets.count_repeats ok (by omega) pv,
      PairedOffsets.count_repeats budget (by simp; omega) (by simp; omega)] at last
  have len : v.length = 2 := by simp only [List.length_cons,List.length_nil] at last; omega
  obtain ⟨y, _, perm, correction⟩ := repeat_shape len cap middle
  have small : h.sum ≤ 2*a := by omega
  rw [perm.sum_nat] at cost
  obtain ⟨n, even⟩ := lower_even k (a-1) v
  rcases raise_shape (a := a) (n := n) ph small (by omega) with tie | short
  · subst h
    simp only [List.sum_cons,List.sum_nil] at cost
    have : y = b+1 := by omega
    exact ⟨.refl _, this ▸ perm⟩
  · rw [correction] at first
    exact (exclude_short height gap cost short first).elim

end PrimeGeometry.Squares.ReadingJumpUpper
