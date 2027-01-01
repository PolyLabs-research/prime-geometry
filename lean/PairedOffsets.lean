import Paired

/-!
# Five actual offsets identify a paired candidate

The samples are raw offsets. The shifts and centres of a rival are
unknown. We recover the two raises using three early positions and
the two repeats using two late ones. An endpoint may be redundant.
-/

namespace PrimeGeometry.Squares.PairedOffsets

open DoubleRaise
open Mixed (M)

private theorem zero_before {k i j : Nat} {v : List Nat} (le : i ≤ j)
    (zero : copies k j v = 0) : copies k i v = 0 := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [copies] at zero
    rw [copies, ih (by split at zero <;> omega)]
    split <;> split at zero <;> omega

/-- A single active repeat already forces an unshifted correction
    of at least twice the remaining distance to the endpoint. -/
theorem no_shift {k j s : Nat} {h v : List Nat} (budget : h.sum+v.sum ≤ k)
    (small : j+s < k) (eq : offset k h v j + j^2 = k^2 + 2*s) :
    copies k j v = 0 := by
  have lo := (centre_band (i := j) budget (by omega)).1
  unfold centre at lo
  have sq (a b : Nat) : (a+b)^2 = a^2 + 2*a*b + b^2 := by grind
  rw [sq k, sq j] at lo
  by_cases zero : copies k j v = 0
  · exact zero
  · have big := Nat.mul_le_mul_left (2*k-2*j) (show 1 ≤ copies k j v by omega)
    rw [Nat.mul_one, Nat.sub_mul] at big
    omega

/-- The first three samples recover both raises and the repeat total. -/
theorem early {k r a b d e : Nat} {h v : List Nat}
    (ha : 0 < a) (ab : a ≤ b) (he : 0 < e) (ed : e ≤ d)
    (total : a+b+d+e = r) (cost : h.sum+v.sum = r) (fit : r ≤ k)
    (ph : ∀ x ∈ h, 0 < x)
    (agree : ∀ i ∈ [a-1,a,b], offset k h v i = offset k [a,b] [d,e] i) :
    (h = [a,b] ∨ h = [b,a]) ∧ v.sum = d+e := by
  have budget : h.sum+v.sum ≤ k := by omega
  have target : copies k b [d,e] = 0 := by
    simp [copies, show ¬ k ≤ b+d by omega, show ¬ k ≤ b+e by omega]
  have mid : centre k [a,b] [d,e] b = M k (d+e) := by
    rw [Paired.centres ha ab he ed total fit (by omega),
      ite_eq_right (show ¬ b < a by omega), ite_eq_right (Nat.lt_irrefl b),
      ite_eq_left (show b < k-d by omega)]
  have zero : copies k b v = 0 := by
    apply no_shift (s := d+e) budget (by omega)
    rw [agree _ (by simp)]
    simpa [centre, target, M] using mid
  have same (i : Nat) (mem : i ∈ [a-1,a,b]) (le : i ≤ b) :
      centre k h v i = centre k [a,b] [d,e] i := by
    rw [centre, centre, agree i mem, zero_before le zero, zero_before le target]
  have first : centre k h v (a-1) = A k r := by
    rw [same _ (by simp) (by omega), Paired.centres ha ab he ed total fit (by omega),
        ite_eq_left (show a-1 < a by omega)]
  rw [← same b (by simp) (by omega)] at mid
  obtain ⟨vsum,x,y,hxy,lx,ly,_⟩ :=
    first_middle (by omega) cost fit ph (by omega) (by omega) first mid
  refine ⟨?_, vsum⟩
  by_cases lt : a < b
  · have second : centre k h v a = B k r a := by
      rw [same _ (by simp) ab, Paired.centres ha ab he ed total fit (by omega),
        ite_eq_right (Nat.lt_irrefl a), ite_eq_left lt]
    obtain ⟨_,_,f,_,hf⟩ := first_second ha cost fit ph (by omega) (by omega) first second
    have eq : a+f = h.sum := by rcases hf with rfl | rfl <;> simp [Nat.add_comm]
    rw [show f = b by omega] at hf
    exact hf
  · rw [hxy, List.sum_cons, List.sum_cons, List.sum_nil] at cost
    exact Or.inl (by rw [hxy, show x = a by omega, show y = b by omega])

private theorem lower_end {k : Nat} {v : List Nat} (hk : 0 < k)
    (pos : ∀ x ∈ v, 0 < x) :
    lower k (k-1) v + 2*v.length = 2*v.sum := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [List.forall_mem_cons] at pos
    have := ih pos.2
    rw [lower, List.length_cons, List.sum_cons]
    omega

/-- The penultimate offset counts repeats whenever their total
    cost is positive. -/
theorem count_repeats {k : Nat} {h v : List Nat} (budget : h.sum+v.sum ≤ k)
    (nonempty : 0 < v.sum) (pv : ∀ x ∈ v, 0 < x) :
    offset k h v (k-1) = 2*k-1 + 2*v.length := by
  have id := offset_identity budget (i := k-1) (by omega)
  have lo := lower_end (k := k) (by omega) pv
  have quiet := (upper_zero (k-1) h).mpr (by
    intro a ha
    have := cost_le ha
    omega)
  have sq : (k-1)^2+2*k = k^2+1 := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.succ_sub_one]; grind
  omega

/-- For unequal repeats sample the first changed offset after the
    larger repeat enters. For equal repeats sample the boundary itself.
    Moving one step past it would miss the split d+1, d-1. -/
def probe (k d e : Nat) := if e < d then k-d+1 else k-d

/-- For a known repeat total, two late offsets recover the repeats
    without any knowledge of the individual raises. -/
theorem late {k d e : Nat} {h v h' : List Nat} (he : 0 < e) (ed : e ≤ d)
    (budget : h.sum+v.sum ≤ k) (other : h'.sum+d+e ≤ k)
    (pv : ∀ x ∈ v, 0 < x) (vsum : v.sum = d+e)
    (agree : ∀ i ∈ [probe k d e,k-1], offset k h v i = offset k h' [d,e] i) :
    v = [d,e] ∨ v = [e,d] := by
  have target : h'.sum+[d,e].sum ≤ k := by simp; omega
  have len : v.length = 2 := by
    have eq := agree (k-1) (by simp)
    rw [count_repeats budget (by omega) pv,
        count_repeats target (by simp; omega) (by simp; omega)] at eq
    simp only [List.length_cons, List.length_nil] at eq
    omega
  have pair : ∃ x y, v = [x,y] := by
    cases v with
    | nil => simp at len
    | cons x v =>
      cases v with
      | nil => simp at len
      | cons y v =>
        have emp : v = [] := by simpa using len
        exact ⟨x,y,by rw [emp]⟩
  have hi : probe k d e ≤ k := by unfold probe; split <;> omega
  have quiet (l : List Nat) (small : l.sum+d+e ≤ k) :
      upper (probe k d e) l = 0 := by
    apply (upper_zero _ _).mpr
    intro a ha
    have := cost_le ha
    unfold probe
    split <;> omega
  have one := offset_identity budget hi
  have two := offset_identity target hi
  rw [quiet h (by omega), agree _ (by simp)] at one
  rw [quiet h' other] at two
  have eq : lower k (probe k d e) v = lower k (probe k d e) [d,e] := by
    simp only [List.sum_cons, List.sum_nil] at two
    omega
  obtain ⟨x,y,rfl⟩ := pair
  simp only [List.sum_cons, List.sum_nil] at vsum
  simp only [lower, probe] at eq
  have both : (x = d ∧ y = e) ∨ (x = e ∧ y = d) := by split at eq <;> omega
  simpa only [List.cons.injEq, and_true] using both

/-- Five offset values uniquely identify the two raises and the two
    repeats among all positive cost lists at the same budget. -/
theorem samples {k r a b d e : Nat} {h v : List Nat}
    (ha : 0 < a) (ab : a ≤ b) (he : 0 < e) (ed : e ≤ d)
    (total : a+b+d+e = r) (cost : h.sum+v.sum = r) (fit : r ≤ k)
    (ph : ∀ x ∈ h, 0 < x) (pv : ∀ x ∈ v, 0 < x)
    (agree : ∀ i ∈ [a-1,a,b,probe k d e,k-1], offset k h v i = offset k [a,b] [d,e] i) :
    (h = [a,b] ∨ h = [b,a]) ∧ (v = [d,e] ∨ v = [e,d]) := by
  obtain ⟨raises,vsum⟩ := early ha ab he ed total cost fit ph (by
    intro i mem
    apply agree
    simp at mem ⊢
    grind)
  refine ⟨raises, late (k := k) (h := h) (h' := [a,b]) he ed (by omega)
    (by simp; omega) pv vsum ?_⟩
  intro i mem
  apply agree
  simp at mem ⊢
  grind

end PrimeGeometry.Squares.PairedOffsets
