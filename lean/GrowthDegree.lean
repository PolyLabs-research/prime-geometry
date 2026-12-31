import GrowthBase

/-!
# The degree counts distinct part sizes

Column j counts rows of length at least j+1. Each strict drop from
column j to the next therefore represents a row length that actually
occurs, regardless of its multiplicity. Out-of-range heights are zero.
-/

namespace PrimeGeometry.Layers

private theorem column_get {rows : List Nat} (p : Partition rows) (j : Nat) :
    ((conjugate rows)[j]?).getD 0 = columnHeight rows j := by
  by_cases hj : j < rows.headD 0
  · rw [conjugate, List.getElem?_map, List.getElem?_range hj]
    rfl
  · rw [List.getElem?_eq_none (by rw [conjugate_length]; omega)]
    symm
    apply List.countP_eq_zero.mpr
    intro x hx
    have le := p.le_head x hx
    exact fun gt => hj (Nat.lt_of_lt_of_le (of_decide_eq_true gt) le)

private theorem split_column (rows : List Nat) (j : Nat) :
    columnHeight rows j = columnHeight rows (j+1) + rows.count (j+1) := by
  unfold columnHeight
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, List.count_cons, decide_eq_true_eq, beq_iff_eq]
    split <;> split <;> split <;> omega

/-- The gap count at layer j+1 is exactly the multiplicity of the part j+1. -/
theorem column_drop {rows : List Nat} (p : Partition rows) (j : Nat) :
    ((conjugate rows)[j]?).getD 0 - ((conjugate rows)[j+1]?).getD 0 =
      rows.count (j+1) := by
  rw [column_get p, column_get p, split_column rows j, Nat.add_sub_cancel_left]

private theorem degree_columns (a : Label) :
    degree a = (List.range (columns a).length).countP
      (fun j => ((columns a)[j+1]?).getD 0 < ((columns a)[j]?).getD 0) := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    obtain ⟨H,d⟩ := p
    rw [degree, ih, top, List.headD_eq_head?_getD, List.head?_eq_getElem?]
    rw [show columns ((H,d)::a) = H :: columns a by rfl, List.length_cons,
      List.range_succ_eq_map, List.countP_cons, List.countP_map]
    simp only [Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, decide_eq_true_eq]

/-- Count each size once, from one through the largest part. -/
theorem degree_rows (a : Label) (rows : List Nat) (p : Partition rows)
    (h : columns a = conjugate rows) :
    degree a = ((List.range (rows.headD 0)).filter (fun i => i+1 ∈ rows)).length := by
  rw [degree_columns, h, conjugate_length, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro j _
  simp only [decide_eq_true_eq, ← List.count_pos_iff, ← column_drop p j]
  omega

end PrimeGeometry.Layers
