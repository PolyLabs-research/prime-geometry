import Displaced

/-!
# A single raise and a single repeat at every surplus in a row

Use the canonical centre, assigning a repeat boundary to the new
shift. We count positions 0 ≤ i < k, leaving out the final zero.
-/

namespace PrimeGeometry.Squares.Mixed

def U (k r : Nat) := k^2 + 2*r - 1
def M (k d : Nat) := k^2 + 2*d
def D (k : Nat) := (k+1)^2

private theorem upper_cost (i : Nat) {h : List Nat} (pos : ∀ a ∈ h, 0 < a) :
    upper i h + h.length ≤ 2*h.sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons a h ih =>
    rw [List.forall_mem_cons] at pos
    have bound := ih pos.2
    rw [upper, List.length_cons, List.sum_cons]
    split <;> omega

private theorem inactive_all {k i : Nat} {v : List Nat} (zero : copies k i v = 0) :
    inactive k i v = v.sum := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [copies] at zero
    by_cases ge : k ≤ i+d
    · rw [ite_eq_left ge] at zero
      omega
    · rw [ite_eq_right ge] at zero
      rw [inactive, ite_eq_right ge, ih (by omega), List.sum_cons]

private theorem before {k i : Nat} {v : List Nat} (lt : i+v.sum < k) :
    copies k i v = 0 := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [List.sum_cons] at lt
    rw [copies, ite_eq_right (show ¬ k ≤ i+d by omega), ih (by omega)]

/-- U occurs exactly before the cut of a single raise, even when
    the repeat list is arbitrary. -/
theorem left_iff {k r i : Nat} {h v : List Nat} (cost : h.sum+v.sum = r) (fit : r ≤ k)
    (hi : i < k) (pos : ∀ a ∈ h, 0 < a) :
    centre k h v i = U k r ↔ ∃ a, h = [a] ∧ i < a := by
  have budget : h.sum+v.sum ≤ k := by omega
  have positive : 0 < k^2 := Nat.pow_pos (by omega)
  constructor
  · intro eq
    have zero : copies k i v = 0 := by
      by_cases ne : copies k i v = 0
      · exact ne
      have le := Nat.pow_le_pow_left (show k+1 ≤ k+copies k i v by omega) 2
      have band := centre_band budget (Nat.le_of_lt hi)
      have sq : (k+1)^2 = k^2 + 2*k + 1 := by grind
      unfold U at eq
      omega
    rw [centre_formula budget (Nat.le_of_lt hi), inactive_all zero, zero, Nat.add_zero, U] at eq
    have bound := upper_cost i pos
    have small : h.length ≤ 1 := by omega
    cases h with
    | nil => simp only [upper, List.sum_nil] at eq cost; omega
    | cons a h =>
      cases h with
      | nil =>
        refine ⟨a, rfl, ?_⟩
        simp only [upper, List.sum_cons, List.sum_nil] at eq cost
        split at eq <;> omega
      | cons b h => simp at small
  · rintro ⟨a, rfl, lt⟩
    have total : a+v.sum = r := by simpa using cost
    have zero := before (k := k) (i := i) (v := v) (by omega)
    rw [centre_formula budget (Nat.le_of_lt hi), inactive_all zero, zero, Nat.add_zero, U]
    simp only [upper, ite_eq_left lt]
    omega

/-- D occurs exactly on the suffix of a single repeat. -/
theorem right_iff {k i : Nat} {h v : List Nat} (budget : h.sum+v.sum ≤ k)
    (hi : i < k) (pos : ∀ d ∈ v, 0 < d) :
    centre k h v i = D k ↔ ∃ d, v = [d] ∧ k ≤ i+d :=
  first_shift_iff budget (Nat.le_of_lt hi) pos

/-- Every candidate has the unshifted centre determined by its
    total repeat cost throughout this middle interval. -/
theorem middle {k i : Nat} {h v : List Nat}
    (lo : h.sum ≤ i) (hi : i < k-v.sum) :
    centre k h v i = M k v.sum ∧ offset k h v i + i^2 = M k v.sum := by
  have budget : h.sum+v.sum ≤ k := by omega
  have zero : copies k i v = 0 := before (by omega)
  have quiet := (upper_zero i h).mpr (fun _ ha => Nat.le_trans (cost_le ha) lo)
  have eq : centre k h v i = M k v.sum := by
    rw [centre_formula budget (by omega), inactive_all zero, zero, quiet]
    simp [M]
  exact ⟨eq, by simpa [centre, zero] using eq⟩

/-- This interval contains k-r consecutive positions, starting at H. -/
theorem middle_block {k r : Nat} {h v : List Nat} (cost : h.sum+v.sum = r)
    {j : Nat} (hj : j < k-r) :
    centre k h v (h.sum+j) = M k v.sum :=
  (middle (h := h) (v := v) (k := k) (i := h.sum+j) (by omega) (by omega)).1

/-- U and D can coexist only for a single raise and a single
    repeat. Conversely every such pair uses both centres. -/
theorem both_iff {k r : Nat} {h v : List Nat} (cost : h.sum+v.sum = r) (fit : r ≤ k)
    (ph : ∀ a ∈ h, 0 < a) (pv : ∀ d ∈ v, 0 < d) :
    ((∃ i, i < k ∧ centre k h v i = U k r) ∧
     (∃ j, j < k ∧ centre k h v j = D k)) ↔
    ∃ a d, 0 < a ∧ 0 < d ∧ a+d = r ∧ h = [a] ∧ v = [d] := by
  have budget : h.sum+v.sum ≤ k := by omega
  constructor
  · rintro ⟨⟨i, hi, left⟩, ⟨j, hj, right⟩⟩
    obtain ⟨a, rfl, lt⟩ := (left_iff cost fit hi ph).mp left
    obtain ⟨d, rfl, ge⟩ := (right_iff budget hj pv).mp right
    simp only [List.sum_cons, List.sum_nil] at cost
    exact ⟨a, d, by omega, by omega, by omega, rfl, rfl⟩
  · rintro ⟨a, d, ha, hd, total, rfl, rfl⟩
    exact ⟨⟨0, by omega, (left_iff cost fit (by omega) ph).mpr ⟨a, rfl, ha⟩⟩,
           ⟨k-d, by omega, (right_iff budget (by omega) pv).mpr ⟨d, rfl, by omega⟩⟩⟩

/-- The three stretches have lengths a, k-r and d. The middle
    one disappears precisely at the last budget of the row. -/
theorem centres {k r a d i : Nat} (ha : 0 < a) (hd : 0 < d)
    (cost : a+d = r) (fit : r ≤ k) (hi : i < k) :
    centre k [a] [d] i = if i < a then U k r else if i < k-d then M k d else D k := by
  have total : [a].sum+[d].sum = r := by simpa using cost
  have budget : [a].sum+[d].sum ≤ k := by omega
  split
  · rename_i lt
    exact (left_iff total fit hi (by simp [ha])).mpr ⟨a, rfl, lt⟩
  · split
    · have eq := middle (k := k) (i := i) (h := [a]) (v := [d])
        (by simp; omega) (by simp; omega)
      simpa using eq.1
    · exact (right_iff budget hi (by simp [hd])).mpr ⟨d, rfl, by omega⟩

/-- The corresponding offsets use shift zero up to k-d, then shift one. -/
theorem offsets {k r a d i : Nat} (ha : 0 < a) (hd : 0 < d)
    (cost : a+d = r) (fit : r ≤ k) (hi : i < k) :
    offset k [a] [d] i =
      if i < a then U k r - i^2 else if i < k-d then M k d - i^2 else D k - (i+1)^2 := by
  have eq := centres ha hd cost fit hi
  unfold centre at eq
  by_cases lt : i < k-d
  · have zero : copies k i [d] = 0 := before (by simp; omega)
    rw [zero, Nat.add_zero] at eq
    simp only [ite_eq_left lt] at eq ⊢
    split at eq <;> split <;> omega
  · have ge : k ≤ i+d := by omega
    have one : copies k i [d] = 1 := by simp [copies, ge]
    have na : ¬ i < a := by omega
    simp only [one, ite_eq_right na, ite_eq_right lt] at eq ⊢
    omega

end PrimeGeometry.Squares.Mixed
