import Std

/-!
# Where the common square offsets end

Use the two lists of extra costs in CORE.md. A horizontal cost a
increases the first a distinct sizes. A vertical cost d repeats
size d. Zero entries are inert padding. The total extra cost is at
most k, so the two ends cannot act at the same offset.
-/

namespace PrimeGeometry.Squares

def upper (i : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => (if i < a then 2*a-1 else 0) + upper i l

def lower (k i : Nat) : List Nat → Nat
  | [] => 0
  | d :: l => 2*(i+d-k) + lower k i l

def aligned (k : Nat) (h v : List Nat) (i : Nat) : Prop :=
  upper i h = lower k i v

theorem upper_zero (i : Nat) (h : List Nat) :
    upper i h = 0 ↔ ∀ a ∈ h, a ≤ i := by
  induction h with
  | nil => simp [upper]
  | cons a h ih =>
    simp only [upper, Nat.add_eq_zero_iff, ih, List.forall_mem_cons]
    have eq : (if i < a then 2*a-1 else 0) = 0 ↔ a ≤ i := by split <;> omega
    rw [eq]

theorem lower_zero (k i : Nat) (v : List Nat) :
    lower k i v = 0 ↔ ∀ d ∈ v, i+d ≤ k := by
  induction v with
  | nil => simp [lower]
  | cons d v ih =>
    simp only [lower, Nat.add_eq_zero_iff, ih, List.forall_mem_cons]
    have eq : 2*(i+d-k) = 0 ↔ i+d ≤ k := by omega
    rw [eq]

theorem cost_le {a : Nat} {l : List Nat} (mem : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at mem
  | cons x l ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · have := ih h
      omega

theorem aligned_iff {h v : List Nat} {k i : Nat} (cost : h.sum + v.sum ≤ k) :
    aligned k h v i ↔ (∀ a ∈ h, a ≤ i) ∧ (∀ d ∈ v, i+d ≤ k) := by
  rw [← upper_zero, ← lower_zero, aligned]
  by_cases hi : h.sum ≤ i
  · have hz := (upper_zero i h).mpr (fun _ ha => Nat.le_trans (cost_le ha) hi)
    omega
  · have vz := (lower_zero k i v).mpr (by
      intro d hd
      have := cost_le hd
      omega)
    omega

/-- All lists at the specified centre. -/
def atCentre (k H V i : Nat) : Prop :=
  ∀ h v : List Nat, h.sum = H → v.sum = V → aligned k h v i

theorem centre_iff {k H V i : Nat} (cost : H+V ≤ k) :
    atCentre k H V i ↔ H ≤ i ∧ i+V ≤ k := by
  constructor
  · intro all
    have single := all [H] [V] (by simp) (by simp)
    rw [aligned_iff (by simpa using cost)] at single
    simpa using single
  · intro bounds h v hh hv
    apply (aligned_iff (by omega)).mpr
    constructor <;> intro x hx <;> have := cost_le hx <;> omega

/-- Positions shared by the whole budget, after subtracting each centre. -/
def shared (k r i : Nat) : Prop :=
  ∀ H V, H+V = r → atCentre k H V i

theorem shared_iff {k r i : Nat} (cost : r ≤ k) :
    shared k r i ↔ r ≤ i ∧ i+r ≤ k := by
  constructor
  · intro all
    exact ⟨((centre_iff (by omega)).mp (all r 0 (by omega))).1,
      ((centre_iff (by omega)).mp (all 0 r (by omega))).2⟩
  · intro bounds H V eq
    exact (centre_iff (by omega)).mpr (by omega)

/-- A run with w edges (w+1 vertices), with room for m neighbours
    on each side, fits in the shared interval precisely here. -/
theorem shared_run {k r : Nat} (cost : r ≤ k) (w m : Nat) :
    (∃ i, ∀ j, i ≤ j → j ≤ i+w+2*m → shared k r j) ↔ 2*r+w+2*m ≤ k := by
  constructor
  · rintro ⟨i, all⟩
    have a := (shared_iff cost).mp (all i (by omega) (by omega))
    have b := (shared_iff cost).mp (all (i+w+2*m) (by omega) (by omega))
    omega
  · intro enough
    refine ⟨r, ?_⟩
    intro j hj hj'
    exact (shared_iff cost).mpr (by omega)

theorem centre_run {k H V : Nat} (cost : H+V ≤ k) (w m : Nat) :
    (∃ i, ∀ j, i ≤ j → j ≤ i+w+2*m → atCentre k H V j) ↔ H+V+w+2*m ≤ k := by
  constructor
  · rintro ⟨i, all⟩
    have a := (centre_iff cost).mp (all i (by omega) (by omega))
    have b := (centre_iff cost).mp (all (i+w+2*m) (by omega) (by omega))
    omega
  · intro enough
    refine ⟨H, ?_⟩
    intro j hj hj'
    exact (centre_iff cost).mpr (by omega)

theorem pair_overlap {k r v w i : Nat} (cost : r ≤ k) (le : v ≤ w) (cap : w ≤ r) :
    (atCentre k (r-v) v i ∧ atCentre k (r-w) w i) ↔ r-v ≤ i ∧ i+w ≤ k := by
  rw [centre_iff (by omega), centre_iff (by omega)]
  omega

/-- Consecutive centres retain an overlap up to the last surplus. -/
theorem adjacent_centres {k r v : Nat} (cost : r ≤ k) (lt : v < r) :
    (∃ i, atCentre k (r-v) v i ∧ atCentre k (r-(v+1)) (v+1) i) ↔ r < k := by
  constructor
  · rintro ⟨i,both⟩
    have := (pair_overlap cost (Nat.le_succ _) lt).mp both
    omega
  · intro room
    exact ⟨r-v, (pair_overlap cost (Nat.le_succ _) lt).mpr (by omega)⟩

end PrimeGeometry.Squares
