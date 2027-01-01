import Mixed

/-!
# Two raises and one repeat

Use the canonical centres at positions 0 ≤ i < k. The cost lists
may be in either order. A repeat is active at its boundary.
-/

namespace PrimeGeometry.Squares.DoubleRaise

open Mixed

def A (k r : Nat) := k^2 + 2*r - 2
def B (k r a : Nat) := k^2 + 2*r - (2*a+1)

private theorem no_copies (k i : Nat) (v : List Nat) :
    copies k i v = 0 ↔ ∀ d ∈ v, i+d < k := by
  induction v with
  | nil => simp [copies]
  | cons d v ih =>
    simp only [copies, Nat.add_eq_zero_iff, ih, List.forall_mem_cons]
    have eq : (if k ≤ i+d then 1 else 0) = 0 ↔ i+d < k := by split <;> omega
    rw [eq]

private theorem upper_cost (i : Nat) {h : List Nat} (pos : ∀ a ∈ h, 0 < a) :
    upper i h + h.length ≤ 2*h.sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons a h ih =>
    rw [List.forall_mem_cons] at pos
    have bound := ih pos.2
    rw [upper, List.length_cons, List.sum_cons]
    split <;> omega

/-- Below the first shifted square, the shortfall from k²+2r is
    exactly twice the raise cost minus the active correction. -/
theorem shortfall {k r i s : Nat} {h v : List Nat} (cost : h.sum+v.sum = r)
    (fit : r ≤ k) (hi : i < k) :
    centre k h v i = k^2 + 2*r - s ↔ copies k i v = 0 ∧ upper i h+s = 2*h.sum := by
  have budget : h.sum+v.sum ≤ k := by omega
  have positive : 0 < k^2 := Nat.pow_pos (by omega)
  have formula (zero : copies k i v = 0) :
      centre k h v i = k^2 + 2*v.sum + upper i h := by
    have id := offset_identity budget (Nat.le_of_lt hi)
    have quiet := (lower_zero k i v).mpr (by
      intro d mem
      exact Nat.le_of_lt ((no_copies k i v).mp zero d mem))
    rw [centre, zero, Nat.add_zero]
    omega
  constructor
  · intro eq
    have zero : copies k i v = 0 := by
      by_cases zero : copies k i v = 0
      · exact zero
      have le := Nat.pow_le_pow_left (show k+1 ≤ k+copies k i v by omega) 2
      have band := centre_band budget (Nat.le_of_lt hi)
      have sq : (k+1)^2 = k^2 + 2*k + 1 := by grind
      omega
    have := formula zero
    omega
  · rintro ⟨zero, sum⟩
    have := formula zero
    omega

/-- A arises either after a single unit raise and before any repeat,
    or while exactly two raises are both active and there are no others. -/
theorem first_iff {k r i : Nat} {h v : List Nat} (cost : h.sum+v.sum = r)
    (fit : r ≤ k) (hi : i < k) (pos : ∀ x ∈ h, 0 < x) :
    centre k h v i = A k r ↔
    (h = [1] ∧ 1 ≤ i ∧ copies k i v = 0) ∨
    ∃ x y, h = [x,y] ∧ i < x ∧ i < y := by
  rw [A, shortfall cost fit hi]
  constructor
  · rintro ⟨zero, eq⟩
    have bound := upper_cost i pos
    have small : h.length ≤ 2 := by omega
    cases h with
    | nil => simp [upper] at eq
    | cons a h =>
      cases h with
      | nil =>
        left
        simp only [upper, List.sum_cons, List.sum_nil] at eq
        have bounds : a = 1 ∧ 1 ≤ i := by split at eq <;> omega
        exact ⟨by rw [bounds.1], bounds.2, zero⟩
      | cons b h =>
        cases h with
        | nil =>
          right
          refine ⟨a,b,rfl,?_⟩
          simp only [upper, List.sum_cons, List.sum_nil] at eq
          simp only [List.forall_mem_cons] at pos
          split at eq <;> split at eq <;> omega
        | cons c h => simp at small
  · rintro (⟨rfl, ge, zero⟩ | ⟨x,y,rfl,lx,ly⟩)
    · exact ⟨zero, by simp [upper, show ¬ i < 1 by omega]⟩
    · constructor
      · apply (no_copies k i v).mpr
        intro d mem
        have := cost_le mem
        simp only [List.sum_cons, List.sum_nil] at cost
        omega
      · simp only [upper, List.sum_cons, List.sum_nil, ite_eq_left lx, ite_eq_left ly]
        omega

/-- The successive stretches have lengths a, b-a, k-d-b and d.
    The second stretch is empty when both raises have the same size. -/
theorem centres {k r a b d i : Nat} (ha : 0 < a) (ab : a ≤ b) (hd : 0 < d)
    (cost : a+b+d = r) (fit : r ≤ k) (hi : i < k) :
    centre k [a,b] [d] i =
      if i < a then A k r else if i < b then B k r a
      else if i < k-d then M k d else D k := by
  have total : [a,b].sum+[d].sum = r := by simpa using cost
  have budget : [a,b].sum+[d].sum ≤ k := by omega
  by_cases lt : i < k-d
  · have zero : copies k i [d] = 0 := by simp [copies, show ¬ k ≤ i+d by omega]
    have eq := centre_formula budget (Nat.le_of_lt hi)
    rw [eq, zero, Nat.add_zero, A, B, M]
    simp only [inactive, ite_eq_right (show ¬ k ≤ i+d by omega), upper, ite_eq_left lt]
    split <;> split <;> omega
  · have ge : k ≤ i+d := by omega
    simp only [ite_eq_right (show ¬ i < a by omega), ite_eq_right (show ¬ i < b by omega),
      ite_eq_right lt]
    exact (Mixed.right_iff budget hi (by simp [hd])).mpr ⟨d, rfl, ge⟩

/-- The two high unshifted centres determine the smaller raise a.
    The observation at B also bounds the larger raise from below. -/
theorem first_second {k r a i j : Nat} {h v : List Nat}
    (ha : 0 < a) (cost : h.sum+v.sum = r) (fit : r ≤ k)
    (pos : ∀ x ∈ h, 0 < x) (hi : i < k) (hj : j < k)
    (first : centre k h v i = A k r) (second : centre k h v j = B k r a) :
    i < a ∧ a ≤ j ∧ ∃ b, j < b ∧ (h = [a,b] ∨ h = [b,a]) := by
  have eq := ((shortfall cost fit hj (s := 2*a+1)).mp second).2
  rcases (first_iff cost fit hi pos).mp first with ⟨rfl, _⟩ | ⟨x,y,rfl,lx,ly⟩
  · simp only [List.sum_cons, List.sum_nil] at eq
    omega
  · simp only [upper, List.sum_cons, List.sum_nil] at eq
    split at eq <;> split at eq
    · omega
    · exact ⟨by omega, by omega, x, by omega, Or.inr (by rw [show y = a by omega])⟩
    · exact ⟨by omega, by omega, y, by omega, Or.inl (by rw [show x = a by omega])⟩
    · omega

/-- A and a sufficiently low unshifted centre M determine the
    repeat total, even if no shifted centre has been seen. -/
theorem first_middle {k r d i j : Nat} {h v : List Nat}
    (room : d+2 ≤ r) (cost : h.sum+v.sum = r) (fit : r ≤ k)
    (pos : ∀ x ∈ h, 0 < x) (hi : i < k) (hj : j < k)
    (first : centre k h v i = A k r) (mid : centre k h v j = M k d) :
    v.sum = d ∧ ∃ x y, h = [x,y] ∧ i < x ∧ i < y ∧ x ≤ j ∧ y ≤ j := by
  have val : M k d = k^2+2*r-2*(r-d) := by unfold M; omega
  rw [val] at mid
  have eq := ((shortfall cost fit hj).mp mid).2
  rcases (first_iff cost fit hi pos).mp first with ⟨rfl, _⟩ | ⟨x,y,rfl,lx,ly⟩
  · simp only [List.sum_cons, List.sum_nil] at eq
    omega
  · simp only [upper, List.sum_cons, List.sum_nil] at eq cost
    refine ⟨?_,x,y,rfl,lx,ly,?_⟩ <;> split at eq <;> split at eq <;> omega

/-- Seeing all four specified centres anywhere forces the entire
    pair of cost lists, up to swapping the raises. -/
theorem identify {k r a b d : Nat} {h v : List Nat}
    (ha : 0 < a) (ab : a ≤ b) (total : a+b+d = r)
    (cost : h.sum+v.sum = r) (fit : r ≤ k)
    (ph : ∀ x ∈ h, 0 < x) (pv : ∀ x ∈ v, 0 < x)
    (first : ∃ i, i < k ∧ centre k h v i = A k r)
    (second : ∃ j, j < k ∧ centre k h v j = B k r a)
    (mid : ∃ l, l < k ∧ centre k h v l = M k d)
    (last : ∃ u, u < k ∧ centre k h v u = D k) :
    (h = [a,b] ∨ h = [b,a]) ∧ v = [d] := by
  obtain ⟨i,hi,left⟩ := first
  obtain ⟨j,hj,right⟩ := second
  obtain ⟨l,hl,m⟩ := mid
  obtain ⟨u,hu,z⟩ := last
  have budget : h.sum+v.sum ≤ k := by omega
  have vsum := (first_middle (by omega) cost fit ph hi hl left m).1
  obtain ⟨e,he,_⟩ := (Mixed.right_iff budget hu pv).mp z
  obtain ⟨_,_,f,_,hf⟩ := first_second ha cost fit ph hi hj left right
  have eq : a+f = h.sum := by rcases hf with rfl | rfl <;> simp [Nat.add_comm]
  rw [show f = b by omega] at hf
  rw [he] at vsum
  simp only [List.sum_cons, List.sum_nil] at vsum
  exact ⟨hf, by rw [he, show e = d by omega]⟩

/-- With equal raises a, the second stretch is empty. Seeing A at
    position a-1 or later, together with M and D, still forces both
    cost lists. -/
theorem identify_equal {k r a d i : Nat} {h v : List Nat}
    (ha : 0 < a) (total : a+a+d = r) (cost : h.sum+v.sum = r) (fit : r ≤ k)
    (ph : ∀ x ∈ h, 0 < x) (pv : ∀ x ∈ v, 0 < x)
    (lo : a-1 ≤ i) (hi : i < k) (first : centre k h v i = A k r)
    (mid : ∃ l, l < k ∧ centre k h v l = M k d)
    (last : ∃ u, u < k ∧ centre k h v u = D k) :
    h = [a,a] ∧ v = [d] := by
  obtain ⟨l,hl,m⟩ := mid
  obtain ⟨u,hu,z⟩ := last
  have budget : h.sum+v.sum ≤ k := by omega
  obtain ⟨vsum,x,y,rfl,lx,ly,_⟩ := first_middle (by omega) cost fit ph hi hl first m
  obtain ⟨e,rfl,_⟩ := (Mixed.right_iff budget hu pv).mp z
  simp only [List.sum_cons, List.sum_nil] at vsum cost
  rw [show x = a by omega, show y = a by omega, show e = d by omega]
  exact ⟨rfl,rfl⟩

end PrimeGeometry.Squares.DoubleRaise
