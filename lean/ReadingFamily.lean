import ReadingSharp

/-!
# How large a staircase is needed for separated costs?

For any number n of costs the list 2, 4, …, 2n has the least possible
sum among all separated lists of that length. Its sum is n(n+1).
-/

namespace PrimeGeometry.Squares.ReadingFamily

open ReadingSharp

/-- n successive steps of size two, starting two above the base. -/
private def steps (base : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (base+2) :: steps (base+2) n

/-- The least separated list with n entries. -/
def evens (n : Nat) := steps 0 n

private theorem step_length (b n : Nat) : (steps b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [steps, ih]

private theorem step_pairwise (b n : Nat) :
    (∀ x ∈ steps b n, b+2 ≤ x) ∧ (steps b n).Pairwise (fun x y => x+2 ≤ y) := by
  induction n generalizing b with
  | zero => simp [steps]
  | succ n ih =>
    have tail := ih (b+2)
    rw [steps, List.forall_mem_cons, List.pairwise_cons]
    exact ⟨⟨Nat.le_refl _, fun x hx => Nat.le_trans (by omega) (tail.1 x hx)⟩, tail⟩

private theorem advance (b n : Nat) :
    (n+1)*(b+(n+1)+1) = (b+2) + n*(b+2+n+1) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

private theorem step_sum (b n : Nat) : (steps b n).sum = n*(b+n+1) := by
  induction n generalizing b with
  | zero => simp [steps]
  | succ n ih => rw [steps, List.sum_cons, ih, advance]

@[simp] theorem length_evens (n : Nat) : (evens n).length = n := step_length 0 n

@[simp] theorem sum_evens (n : Nat) : (evens n).sum = n*(n+1) := by
  simpa [evens] using step_sum 0 n

theorem separated_evens (n : Nat) : Separated (evens n) := step_pairwise 0 n

theorem positive_evens (n : Nat) : ∀ x ∈ evens n, 0 < x := by
  intro x hx
  have := (separated_evens n).1 x hx
  omega

@[simp] theorem evens_eq_nil {n : Nat} : evens n = [] ↔ n = 0 := by
  rw [← List.length_eq_zero_iff, length_evens]

private theorem least_steps (l : List Nat) (b : Nat)
    (bound : ∀ x ∈ l, b+2 ≤ x) (gap : l.Pairwise (fun x y => x+2 ≤ y)) :
    l.length * (b+l.length+1) ≤ l.sum ∧
    (l.sum = l.length * (b+l.length+1) → l = steps b l.length) := by
  induction l generalizing b with
  | nil => simp [steps]
  | cons a l ih =>
    rw [List.forall_mem_cons] at bound
    rw [List.pairwise_cons] at gap
    have tail := ih (b+2) (by
      intro x hx
      have := gap.1 x hx
      omega) gap.2
    rw [List.length_cons, List.sum_cons, advance]
    refine ⟨by omega, fun eq => ?_⟩
    rw [steps, show a = b+2 by omega, ← tail.2 (by omega)]

/-- A separated list of length n costs at least n(n+1). -/
theorem sum_bound {l : List Nat} (sep : Separated l) :
    l.length * (l.length+1) ≤ l.sum := by
  simpa using (least_steps l 0 sep.1 sep.2).1

/-- Equality forces the even list. -/
theorem sum_eq {l : List Nat} (sep : Separated l) :
    l.sum = l.length * (l.length+1) ↔ l = evens l.length := by
  constructor
  · simpa [evens] using (least_steps l 0 sep.1 sep.2).2
  · intro eq
    exact (congrArg List.sum eq).trans (sum_evens _)

/-- Precisely the heights admitting separated lists of lengths h and v. -/
theorem exists_iff (k h v : Nat) :
    (∃ H V : List Nat, H.length = h ∧ V.length = v ∧
      Separated H ∧ Separated V ∧ H.sum+V.sum ≤ k) ↔
    h*(h+1)+v*(v+1) ≤ k := by
  constructor
  · rintro ⟨H,V,rfl,rfl,sh,sv,fit⟩
    exact Nat.le_trans (Nat.add_le_add (sum_bound sh) (sum_bound sv)) fit
  · intro fit
    exact ⟨evens h, evens v, length_evens h, length_evens v,
      separated_evens h, separated_evens v, by simpa using fit⟩

private theorem step_max (b n : Nat) : ∀ x ∈ steps b n, x ≤ b+2*n := by
  induction n generalizing b with
  | zero => simp [steps]
  | succ n ih =>
    rw [steps, List.forall_mem_cons]
    exact ⟨by omega, fun x hx => by have := ih (b+2) x hx; omega⟩

/-- Put any extra cost on the final entry of a nonempty list. -/
theorem extend {n : Nat} (pos : 0 < n) (extra : Nat) :
    ∃ l : List Nat, l.length = n ∧ Separated l ∧ l.sum = n*(n+1)+extra := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨evens n ++ [2*n+2+extra], by simp, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact (separated_evens n).1 x h
      · simp at h
        omega
    · refine List.pairwise_append.mpr ⟨(separated_evens n).2, by simp, ?_⟩
      intro x hx y hy
      have := step_max 0 n x hx
      simp at hy
      omega
    · simp only [List.sum_append, sum_evens, List.sum_cons, List.sum_nil, Nat.add_mul,
        Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega

/-- Every surplus at or above the threshold works when at least one
    of the two lists is nonempty. -/
theorem exact_cost_iff (h v r : Nat) (nonempty : 0 < h+v) :
    (∃ H V : List Nat, H.length = h ∧ V.length = v ∧
      Separated H ∧ Separated V ∧ H.sum+V.sum = r) ↔
    h*(h+1)+v*(v+1) ≤ r := by
  constructor
  · rintro ⟨H,V,rfl,rfl,sh,sv,rfl⟩
    exact Nat.add_le_add (sum_bound sh) (sum_bound sv)
  · intro fit
    let extra := r-(h*(h+1)+v*(v+1))
    by_cases pos : 0 < v
    · obtain ⟨V, len, sep, sum⟩ := extend pos extra
      exact ⟨evens h, V, length_evens h, len, separated_evens h, sep, by
        rw [sum_evens, sum]
        unfold extra
        omega⟩
    · obtain ⟨H, len, sep, sum⟩ := extend (show 0 < h by omega) extra
      exact ⟨H, evens v, len, length_evens v, sep, separated_evens v, by
        rw [sum_evens, sum]
        unfold extra
        omega⟩

end PrimeGeometry.Squares.ReadingFamily
