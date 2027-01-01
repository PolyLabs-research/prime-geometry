import SquareCore

/-!
# Sharp length of a local run of consecutive squares

A run from l to u includes both endpoints. Its gaps must be the
successive odd numbers 2*(i+s)+1 for some index shift s ≥ 0.
The two lists have the meaning in SquareCore.lean.
-/

namespace PrimeGeometry.Squares

def jump (i : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => (if a = i+1 then 2*i+1 else 0) + jump i l

def copies (k i : Nat) : List Nat → Nat
  | [] => 0
  | d :: l => (if k ≤ i+d then 1 else 0) + copies k i l

def gap (k : Nat) (h v : List Nat) (i : Nat) :=
  2*i+1 + jump i h + 2*copies k i v

theorem upper_step (i : Nat) (h : List Nat) :
    upper i h = upper (i+1) h + jump i h := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [upper, jump]; grind

theorem lower_step (k i : Nat) (v : List Nat) :
    lower k (i+1) v = lower k i v + 2*copies k i v := by
  induction v with
  | nil => rfl
  | cons d v ih => simp only [lower, copies]; split <;> omega

theorem gap_eq (k i : Nat) (h v : List Nat) :
    gap k h v i + i^2 + upper (i+1) h + lower k i v =
    (i+1)^2 + upper i h + lower k (i+1) v := by
  have sq : (i+1)^2 = i^2 + 2*i + 1 := by grind
  have hu := upper_step i h
  have hv := lower_step k i v
  unfold gap
  omega

def Run (k : Nat) (h v : List Nat) (l u : Nat) : Prop :=
  l ≤ u ∧ u ≤ k ∧ ∃ s : Nat, ∀ i, l ≤ i → i < u → gap k h v i = 2*(i+s)+1

def limit (k r : Nat) := max (k+1-r) ((2*(k+1)+1-r+3)/4)

/-- Select the largest and second largest costs, using zero as padding. -/
private theorem tips (xs : List Nat) :
    ∃ a t, t ≤ a ∧ a+t ≤ xs.sum ∧ ∀ n ∈ xs, n = a ∨ n ≤ t := by
  induction xs with
  | nil => exact ⟨0,0,by decide,by decide,by simp⟩
  | cons b xs ih =>
    obtain ⟨a,t,le,cap,all⟩ := ih
    simp only [List.sum_cons, List.forall_mem_cons]
    by_cases big : a ≤ b
    · refine ⟨b,a,by omega,by omega,by omega,?_⟩
      intro n hn
      have := all n hn
      omega
    · refine ⟨a,max b t,by omega,by omega,by omega,?_⟩
      intro n hn
      have := all n hn
      omega

private theorem no_jump {i : Nat} {xs : List Nat} (none : ∀ a ∈ xs, a ≠ i+1) :
    jump i xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.forall_mem_cons] at none
    simp [jump,none.1,ih none.2]

private theorem no_copies {k i : Nat} {xs : List Nat} (none : ∀ d ∈ xs, i+d < k) :
    copies k i xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.forall_mem_cons] at none
    simp [copies,Nat.not_le.mpr none.1,ih none.2]

private theorem same_copies {k i j : Nat} {xs : List Nat}
    (same : ∀ d ∈ xs, k ≤ i+d ↔ k ≤ j+d) : copies k i xs = copies k j xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.forall_mem_cons] at same
    simp only [copies,same.1,ih same.2]

/-- Three possible runs suffice for the lower bound. -/
theorem guaranteed {k r : Nat} (hk : r ≤ k) (h v : List Nat) (cost : h.sum+v.sum = r) :
    ∃ l u, Run k h v l u ∧ limit k r ≤ u+1-l := by
  obtain ⟨a,t,ht,ha,top⟩ := tips h
  obtain ⟨d,e,he,hd,bot⟩ := tips v
  have mid : Run k h v a (k-d) := by
    refine ⟨by omega, by omega, 0, ?_⟩
    intro i lo hi
    have j : jump i h = 0 := no_jump (by intro x hx; have := top x hx; omega)
    have c : copies k i v = 0 := no_copies (by intro x hx; have := bot x hx; omega)
    unfold gap
    omega
  have tail : Run k h v (k-d) (k-e) := by
    refine ⟨by omega, by omega, copies k (k-d) v, ?_⟩
    intro i lo hi
    have j : jump i h = 0 := no_jump (by intro x hx; have := top x hx; omega)
    have c : copies k i v = copies k (k-d) v :=
      same_copies (by intro x hx; have := bot x hx; omega)
    unfold gap
    omega
  by_cases good : limit k r ≤ k-d+1-a
  · exact ⟨_,_,mid,good⟩
  by_cases last : limit k r ≤ k-e+1-(k-d)
  · exact ⟨_,_,tail,last⟩
  unfold limit at *
  have first : Run k h v t (a-1) := by
    refine ⟨by omega, by omega, 0, ?_⟩
    intro i lo hi
    have j : jump i h = 0 := no_jump (by intro x hx; have := top x hx; omega)
    have c : copies k i v = 0 := no_copies (by intro x hx; have := bot x hx; omega)
    unfold gap
    omega
  exact ⟨_,_,first,by omega⟩

private theorem copies_mono (k i j : Nat) (v : List Nat) (le : i ≤ j) :
    copies k i v ≤ copies k j v := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons a v ih => simp only [copies]; grind

/-- A doubled size gap cannot lie inside an odd-gap run. -/
private theorem ends_at_jump {k a b l u : Nat} {v : List Nat}
    (run : Run k [a,b] v l u) (diff : a = b → a = 0) :
    (u < a ∨ a ≤ l) ∧ (u < b ∨ b ≤ l) := by
  obtain ⟨_,_,s,step⟩ := run
  constructor
  · by_cases inside : l < a ∧ a ≤ u
    · have eq := step (a-1) (by omega) (by omega)
      have exactJump : jump (a-1) [a,b] = 2*(a-1)+1 := by
        simp [jump, show a-1+1 = a by omega, show b ≠ a by omega]
      rw [gap, exactJump] at eq
      omega
    · omega
  · by_cases inside : l < b ∧ b ≤ u
    · have eq := step (b-1) (by omega) (by omega)
      have exactJump : jump (b-1) [a,b] = 2*(b-1)+1 := by
        simp [jump, show b-1+1 = b by omega, show a ≠ b by omega]
      rw [gap, exactJump] at eq
      omega
    · omega

/-- A new repeated row changes the index shift, so the run cannot
    include gaps on both sides of the change. -/
private theorem ends_at_copy {k a b d l u : Nat} {v : List Nat}
    (run : Run k [a,b] (d::v) l u) (diff : a = b → a = 0) :
    u ≤ k-d ∨ k-d ≤ l := by
  by_cases inside : l < k-d ∧ k-d < u
  · have stops := ends_at_jump run diff
    obtain ⟨_,_,s,step⟩ := run
    have before := step (k-d-1) (by omega) (by omega)
    have after := step (k-d) (by omega) (by omega)
    have mono := copies_mono k (k-d-1) (k-d) v (by omega)
    have clean : ∀ i, l ≤ i → i < u → jump i [a,b] = 0 := by
      intro i hl hu
      apply no_jump
      simp
      omega
    rw [gap,clean _ (by omega) (by omega),copies, ite_eq_right (show ¬ k ≤ k-d-1+d by omega)] at before
    rw [gap,clean _ (by omega) (by omega),copies, ite_eq_left (show k ≤ k-d+d by omega)] at after
    omega
  · omega

/-- With one positive raise and one repeat, a run cannot span the jump
    or continue on both sides of the change in square index. -/
theorem single_breaks {k a d l u : Nat} (pos : 0 < a)
    (run : Run k [a] [d] l u) :
    (u < a ∨ a ≤ l) ∧ (u ≤ k-d ∨ k-d ≤ l) := by
  have padded : Run k [a,0] [d] l u := by
    simpa [Run,gap,jump] using run
  exact ⟨(ends_at_jump padded (by omega)).1, ends_at_copy padded (by omega)⟩

/-- The advertised bound is attained at every height and surplus.
    One vertical cost, up to two horizontal costs, and spare ones suffice. -/
theorem sharp {k r : Nat} (hk : r ≤ k) :
    ∃ h v : List Nat, h.sum+v.sum = r ∧
      ∀ l u, Run k h v l u → u+1-l ≤ limit k r := by
  let L := limit k r
  let D := k+1-L
  let d := min D (L-1)
  let a := D-d
  let b := a-L
  let spare := r-(a+b+d)
  have info : 1 ≤ L ∧ L ≤ k+1 ∧ k+1 ≤ r+L ∧ 2*(k+1)+1 ≤ r+4*L := by
    unfold L limit
    omega
  have fit : a+b+d ≤ r := by omega
  have dims : b ≤ a ∧ b ≤ L ∧ a ≤ b+L ∧ d+1 ≤ L ∧ a+d+L = k+1 := by omega
  refine ⟨[a,b], d::List.replicate spare 1, ?_, ?_⟩
  · have ones : ∀ n, (List.replicate n 1).sum = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ,ih,Nat.add_comm]
    simp only [List.sum_cons,List.sum_nil,ones]
    omega
  · intro l u run
    have stops := ends_at_jump run (by omega)
    have corner := ends_at_copy run (by omega)
    have hu := run.2.1
    change u+1-l ≤ L
    omega

end PrimeGeometry.Squares
