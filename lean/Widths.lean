import Std

/-!
# Which partitions have room for a blocked visit?

Deleting a column of height H changes a width n to n + 1 − 2H. A
surviving blocked zero must still fit. We check the resulting inequality
at every level, then express it in terms of the largest row of the
partition. Row and column indices start at zero.
-/

namespace PrimeGeometry.Layers

def Widths : Nat → List Nat → Prop
  | n, [] => 0 < n
  | n, H :: tail => 0 < H ∧ 2*H < n+1 ∧ Widths (n+1-2*H) tail

private theorem length_le_sum (cols : List Nat) (pos : ∀ x ∈ cols, 0 < x) :
    cols.length ≤ cols.sum := by
  induction cols with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons]
    have hp := pos x (.head _)
    have lt := ih (fun y hy => pos y (.tail _ hy))
    omega

/-- The final width is positive precisely when every intermediate
    width is positive. This only needs positivity of column heights. -/
theorem widths_iff (n : Nat) (cols : List Nat) (pos : ∀ x ∈ cols, 0 < x) :
    Widths n cols ↔ 2*cols.sum < n + cols.length := by
  induction cols generalizing n with
  | nil => simp [Widths]
  | cons x xs ih =>
    have hp := pos x (.head _)
    have ht : ∀ y ∈ xs, 0 < y := fun y hy => pos y (.tail _ hy)
    have len := length_le_sum xs ht
    rw [Widths, ih _ ht, List.sum_cons, List.length_cons]
    omega

/-- A partition is listed from its largest part to its smallest. -/
def Partition (rows : List Nat) : Prop :=
  (∀ x ∈ rows, 0 < x) ∧ rows.Pairwise (· ≥ ·)

def columnHeight (rows : List Nat) (j : Nat) :=
  rows.countP fun x => j < x

def conjugate (rows : List Nat) :=
  (List.range (rows.headD 0)).map (columnHeight rows)

theorem conjugate_length (rows : List Nat) : (conjugate rows).length = rows.headD 0 := by
  simp [conjugate]

private theorem column_mono (rows : List Nat) {i j : Nat} (h : i < j) :
    columnHeight rows j ≤ columnHeight rows i := by
  unfold columnHeight
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    split <;> split <;> omega

theorem conjugate_partition (rows : List Nat) : Partition (conjugate rows) := by
  constructor
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have lt := List.mem_range.mp hj
    apply List.countP_pos_iff.mpr
    cases rows with
    | nil => simp at lt
    | cons x xs => exact ⟨x, .head _, decide_eq_true lt⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h => column_mono rows h) List.pairwise_lt_range

theorem Partition.le_head {rows : List Nat} (p : Partition rows) (x : Nat) (hx : x ∈ rows) :
    x ≤ rows.headD 0 := by
  cases rows with
  | nil => contradiction
  | cons y ys =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp p.2).1 _ h

private theorem count_lt (n x : Nat) :
    (List.range n).countP (fun j => j < x) = min n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
    split <;> omega

private theorem add_row (x : Nat) (rows indices : List Nat) :
    (indices.map (columnHeight (x :: rows))).sum =
    (indices.map (columnHeight rows)).sum + indices.countP (fun j => j < x) := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    simp only [columnHeight, List.countP_cons]
    omega

private theorem sum_columns (n : Nat) (rows : List Nat) (bound : ∀ x ∈ rows, x ≤ n) :
    ((List.range n).map (columnHeight rows)).sum = rows.sum := by
  induction rows with
  | nil =>
    generalize List.range n = indices
    induction indices with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]; rfl
  | cons x xs ih =>
    rw [add_row, count_lt, Nat.min_eq_right (bound x (.head _)),
      ih (fun y hy => bound y (.tail _ hy)), List.sum_cons, Nat.add_comm]

theorem conjugate_sum {rows : List Nat} (p : Partition rows) :
    (conjugate rows).sum = rows.sum :=
  sum_columns _ _ p.le_head

/-- A square at row i and column j may be tested in either direction. -/
theorem column_iff {rows : List Nat} (p : Partition rows) (i j : Nat) (hi : i < rows.length) :
    i < columnHeight rows j ↔ j < rows[i] := by
  induction rows generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    have sorted := List.pairwise_cons.mp p.2
    have tail : Partition xs := ⟨fun y hy => p.1 y (.tail _ hy), sorted.2⟩
    by_cases hj : j < x
    · have h : columnHeight (x :: xs) j = columnHeight xs j + 1 := by
        simp [columnHeight, hj]
      rw [h]
      cases i with
      | zero => exact iff_of_true (Nat.zero_lt_succ _) hj
      | succ i =>
        rw [Nat.succ_lt_succ_iff, List.getElem_cons_succ]
        exact ih tail i (Nat.lt_of_succ_lt_succ hi)
    · have h : columnHeight (x :: xs) j = 0 := by
        apply List.countP_eq_zero.mpr
        intro y hy
        have le : y ≤ x := p.le_head y hy
        exact fun h => hj (Nat.lt_of_lt_of_le (of_decide_eq_true h) le)
      have le : (x :: xs)[i] ≤ x := p.le_head _ (List.getElem_mem hi)
      rw [h]
      omega

/-- Reversing the roles of rows and columns loses no information. -/
theorem conjugate_involutive {rows : List Nat} (p : Partition rows) :
    conjugate (conjugate rows) = rows := by
  have len : (conjugate (conjugate rows)).length = rows.length := by
    rw [conjugate_length]
    cases rows with
    | nil => rfl
    | cons x xs =>
      have pos := p.1 x (.head _)
      have h : columnHeight (x :: xs) 0 = (x :: xs).length :=
        List.countP_eq_length.mpr (fun y hy => decide_eq_true (p.1 y hy))
      unfold conjugate
      rw [List.headD_cons]
      cases x with
      | zero => contradiction
      | succ x => rw [List.range_succ_eq_map, List.map_cons, List.headD_cons, h]
  apply List.ext_getElem len
  intro i h hi
  unfold conjugate at h ⊢
  rw [List.getElem_map, List.getElem_range]
  unfold columnHeight
  rw [List.countP_map]
  have bound := p.le_head _ (List.getElem_mem hi)
  rw [← Nat.min_eq_right bound, ← count_lt]
  apply List.countP_congr
  intro j _
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact column_iff p i j hi

/-- The precise admissibility test on a partition of budget b. -/
theorem partition_widths (n b : Nat) {rows : List Nat} (p : Partition rows) (hb : rows.sum = b) :
    Widths n (conjugate rows) ↔ 2*b < n + rows.headD 0 := by
  rw [widths_iff _ _ (conjugate_partition rows).1, conjugate_sum p, conjugate_length, hb]

end PrimeGeometry.Layers
