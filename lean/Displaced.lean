import SquareOffsets

/-!
# Reading the shift from the centre of a square arc

Assign a boundary vertex to the new arc. Thus a cost d contributes
to the shift from i = k-d onwards. Use the positive cost lists for
the canonical representation, with no zero padding.
-/

namespace PrimeGeometry.Squares

def inactive (k i : Nat) : List Nat → Nat
  | [] => 0
  | d :: v => (if k ≤ i+d then 0 else d) + inactive k i v

def centre (k : Nat) (h v : List Nat) (i : Nat) :=
  offset k h v i + (i + copies k i v)^2

private theorem split_cost (k i : Nat) (v : List Nat) :
    lower k i v + 2 * inactive k i v + 2*k*copies k i v =
    2*v.sum + 2*i*copies k i v := by
  induction v with
  | nil => simp [inactive, lower, copies]
  | cons d v ih =>
    simp only [inactive, lower, copies, List.sum_cons, Nat.mul_add]
    split <;> simp only [Nat.mul_one, Nat.mul_zero] <;> omega

theorem centre_formula {k i : Nat} {h v : List Nat}
    (cost : h.sum+v.sum ≤ k) (hi : i ≤ k) :
    centre k h v i = (k + copies k i v)^2 + upper i h + 2*inactive k i v := by
  have := offset_identity cost hi
  have := split_cost k i v
  unfold centre
  have sq (a b : Nat) : (a+b)^2 = a^2 + 2*a*b + b^2 := by grind
  rw [sq, sq k]
  omega

private theorem inactive_le (k i : Nat) (v : List Nat) :
    inactive k i v ≤ v.sum := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons d v ih => rw [inactive, List.sum_cons]; split <;> omega

private theorem upper_le_twice (i : Nat) (h : List Nat) : upper i h ≤ 2*h.sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons a h ih => rw [upper, List.sum_cons]; split <;> omega

theorem centre_band {k i : Nat} {h v : List Nat}
    (cost : h.sum+v.sum ≤ k) (hi : i ≤ k) :
    (k + copies k i v)^2 ≤ centre k h v i ∧
    centre k h v i < (k + copies k i v + 1)^2 := by
  have := inactive_le k i v
  have := upper_le_twice i h
  have sq (a : Nat) : (a+1)^2 = a^2+2*a+1 := by grind
  rw [centre_formula cost hi, sq]
  omega

/-- Equal canonical centres force equal shifts, even in different partitions. -/
theorem centre_shift {k i j : Nat} {h v h' v' : List Nat}
    (cost : h.sum+v.sum ≤ k) (cost' : h'.sum+v'.sum ≤ k) (hi : i ≤ k) (hj : j ≤ k)
    (eq : centre k h v i = centre k h' v' j) :
    copies k i v = copies k j v' := by
  have a := centre_band cost hi
  have b := centre_band cost' hj
  rcases Nat.lt_trichotomy (copies k i v) (copies k j v') with lt | same | gt
  · have := Nat.pow_le_pow_left (show k+copies k i v+1 ≤ k+copies k j v' by omega) 2
    omega
  · exact same
  · have := Nat.pow_le_pow_left (show k+copies k j v'+1 ≤ k+copies k i v by omega) 2
    omega

theorem same_index {k i j : Nat} {h v h' v' : List Nat}
    (cost : h.sum+v.sum ≤ k) (cost' : h'.sum+v'.sum ≤ k) (hi : i ≤ k) (hj : j ≤ k)
    (eq : centre k h v i = centre k h' v' j)
    (same : offset k h v i = offset k h' v' j) : i = j := by
  have shift := centre_shift cost cost' hi hj eq
  unfold centre at eq
  rw [same, shift] at eq
  have sq (a b : Nat) (lt : a < b) : a^2 < b^2 := by
    have := Nat.pow_le_pow_left (show a+1 ≤ b from lt) 2
    have : (a+1)^2 = a^2+2*a+1 := by grind
    omega
  rcases Nat.lt_trichotomy i j with lt | same | gt
  · have := sq (i+copies k j v') (j+copies k j v') (by omega)
    omega
  · exact same
  · have := sq (j+copies k j v') (i+copies k j v') (by omega)
    omega

private theorem singleton_of_one {k i : Nat} {v : List Nat}
    (pos : ∀ d ∈ v, 0 < d) (one : copies k i v = 1) (zero : inactive k i v = 0) :
    ∃ d, v = [d] ∧ k ≤ i+d := by
  cases v with
  | nil => simp [copies] at one
  | cons d v =>
    rw [List.forall_mem_cons] at pos
    by_cases ge : k ≤ i+d
    · refine ⟨d, ?_, ge⟩
      cases v with
      | nil => rfl
      | cons e v =>
        have := pos.2 e (by simp)
        simp only [copies, inactive, ite_eq_left ge] at one zero
        split at one <;> rename_i h
        · omega
        · rw [ite_eq_right h] at zero
          omega
    · simp only [inactive, ite_eq_right ge] at zero
      omega

/-- Exactly one repeated size, from the index where it enters onwards. -/
theorem first_shift_iff {k i : Nat} {h v : List Nat}
    (cost : h.sum+v.sum ≤ k) (hi : i ≤ k) (pos : ∀ d ∈ v, 0 < d) :
    centre k h v i = (k+1)^2 ↔ ∃ d, v = [d] ∧ k ≤ i+d := by
  constructor
  · intro eq
    have band := centre_band cost hi
    have one : copies k i v = 1 := by
      by_cases small : copies k i v = 0
      · rw [small, Nat.add_zero] at band
        omega
      by_cases big : 2 ≤ copies k i v
      · have le := Nat.pow_le_pow_left (show k+2 ≤ k+copies k i v by omega) 2
        have : (k+2)^2 = (k+1)^2+2*k+3 := by grind
        omega
      omega
    rw [centre_formula cost hi, one] at eq
    exact singleton_of_one pos one (by omega)
  · rintro ⟨d, rfl, ge⟩
    have bound : h.sum+d ≤ k := by simpa using cost
    have zero := (upper_zero i h).mpr (by
      intro a ha
      have := cost_le ha
      omega)
    simp [centre_formula cost hi, zero, inactive, copies, ge]

theorem shifted_suffix {k i d : Nat} {h : List Nat}
    (cost : h.sum+d ≤ k) (hi : i ≤ k) (active : k ≤ i+d) :
    offset k h [d] i + (i+1)^2 = (k+1)^2 := by
  have hcost : h.sum+[d].sum ≤ k := by simpa using cost
  have zero := (upper_zero i h).mpr (by
    intro a ha
    have := cost_le ha
    omega)
  simpa [centre, copies, inactive, active, zero] using centre_formula hcost hi

/-- With only one repeated size, a cut of length m has
distance at most m² + 2 from the displaced centre on the entire prefix. -/
theorem prefix_distance {k i m : Nat} {h : List Nat}
    (fit : m ≤ k) (cost : h.sum ≤ m) (lt : i < m) :
    offset k h [k-m] i < (k+1)^2 ∧
    (k+1)^2 ≤ offset k h [k-m] i + m^2 + 2 := by
  have hcost : h.sum+[k-m].sum ≤ k := by simp; omega
  have id := offset_identity hcost (show i ≤ k by omega)
  simp only [lower, show i+(k-m)-k = 0 by omega, List.sum_cons, List.sum_nil] at id
  have := upper_le_twice i h
  have := Nat.pow_le_pow_left (show i ≤ m-1 by omega) 2
  have sq : (k+1)^2 = k^2+2*k+1 := by grind
  have step : (m-1)^2 + 2*m = m^2+1 := by
    cases m with
    | zero => omega
    | succ m => rw [Nat.succ_sub_one]; grind
  omega

private theorem quiet_end {k i : Nat} {w : List Nat} (none : ∀ e ∈ w, i+e < k) :
    copies k i w = 0 ∧ inactive k i w = w.sum := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons e w ih =>
    rw [List.forall_mem_cons] at none
    have tail := ih none.2
    simp [copies, inactive, Nat.not_le.mpr none.1, tail.1, tail.2]

/-- One active repeat and any number of smaller, inactive repeats. -/
theorem shifted_middle {k i d : Nat} {h w : List Nat}
    (cost : h.sum+(d+w.sum) ≤ k) (hi : i ≤ k) (active : k ≤ i+d)
    (none : ∀ e ∈ w, i+e < k) :
    centre k h (d::w) i = (k+1)^2 + 2*w.sum ∧
    offset k h (d::w) i + (i+1)^2 = (k+1)^2 + 2*w.sum := by
  have hcost : h.sum+(d::w).sum ≤ k := by simpa using cost
  have zero := (upper_zero i h).mpr (by
    intro a ha
    have := cost_le ha
    omega)
  obtain ⟨ct, val⟩ := quiet_end none
  have eq : centre k h (d::w) i = (k+1)^2 + 2*w.sum := by
    simp [centre_formula hcost hi, zero, copies, inactive, active, ct, val]
  exact ⟨eq, by simpa [centre, copies, active, ct] using eq⟩

end PrimeGeometry.Squares
