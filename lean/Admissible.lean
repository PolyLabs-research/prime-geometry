import Widths
import Families
import Spacing

/-!
# Which column lists have a positive cycle count?

There is at least one way to distribute any nonnegative number of
extra pairs at positive width. Taking the actual least period of that
pattern gives a label with a positive contribution at each layer.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Patterns

theorem census_pos (n : Nat) (a : Label) (ha : Valid n a) :
    0 < (census n a).period := by
  induction a generalizing n with
  | nil => exact Nat.zero_lt_one
  | cons p a ih =>
    obtain ⟨H,d⟩ := p
    rw [Valid] at ha
    obtain ⟨_, width, _, div, tail⟩ := ha
    have hd := Nat.pos_of_dvd_of_pos div (Nat.sub_pos_of_lt width)
    have hp := Nat.lcm_pos (ih _ tail) hd
    rw [census]
    exact Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)

/-- Dropping the spacing periods from a valid label leaves a partition
    with all intermediate widths positive. -/
theorem Valid.partition_widths {n : Nat} {a : Label} (ha : Valid n a) :
    Partition (columns a) ∧ Widths n (columns a) := by
  induction a generalizing n with
  | nil =>
    rw [Valid] at ha
    exact ⟨⟨by simp [columns], .nil⟩, ha⟩
  | cons p a ih =>
    obtain ⟨H,d⟩ := p
    rw [Valid] at ha
    obtain ⟨hp, width, bound, _, tail⟩ := ha
    obtain ⟨part, ws⟩ := ih tail
    change Partition (H :: columns a) ∧ Widths n (H :: columns a)
    refine ⟨⟨?_, List.pairwise_cons.mpr ⟨?_, part.2⟩⟩, ⟨hp, width, ws⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact hp
      · exact part.1 x h
    · intro x hx
      exact Nat.le_trans (part.le_head x hx) bound

private theorem choose_label (n : Nat) (cols : List Nat)
    (p : Partition cols) (w : Widths n cols) :
    ∃ a : Label, Valid n a ∧ columns a = cols ∧ 0 < (census n a).cycles := by
  induction cols generalizing n with
  | nil => exact ⟨[], w, rfl, Nat.zero_lt_one⟩
  | cons H tail ih =>
    rw [Widths] at w
    obtain ⟨ph, width, ws⟩ := w
    let h := n+1-2*H
    have hh : 0 < h := Nat.sub_pos_of_lt width
    have rest : Partition tail :=
      ⟨fun x hx => p.1 x (.tail _ hx), (List.pairwise_cons.mp p.2).2⟩
    obtain ⟨a, ha, eq, positive⟩ := ih h rest ws
    have bound : top a ≤ H := by
      rw [top, eq]
      cases tail with
      | nil => exact Nat.zero_le _
      | cons x xs => exact (List.pairwise_cons.mp p.2).1 x (.head _)
    obtain ⟨d, div, count⟩ := has_pattern h (H - top a) hh
    have hd := Nat.pos_of_dvd_of_pos div hh
    have period := census_pos h a ha
    have copies := Nat.div_pos
      (Nat.le_of_dvd (Nat.mul_pos period count) (copies_dvd _ _ _ _ hh hd))
      (Nat.lcm_pos period hd)
    refine ⟨(H,d) :: a, ?_, ?_, ?_⟩
    · rw [Valid]
      exact ⟨ph, width, bound, div, ha⟩
    · exact congrArg (H :: ·) eq
    · rw [census]
      exact Nat.mul_pos positive copies

/-- The inequality is necessary and sufficient for some choice of
    spacing periods to give a positive count at this partition. -/
theorem admissible (n : Nat) (cols : List Nat) :
    (∃ a : Label, Valid n a ∧ columns a = cols ∧ 0 < (census n a).cycles) ↔
    Partition cols ∧ 2*cols.sum < n+cols.length := by
  constructor
  · rintro ⟨a, ha, rfl, _⟩
    obtain ⟨p, w⟩ := ha.partition_widths
    exact ⟨p, (widths_iff _ _ p.1).mp w⟩
  · rintro ⟨p, bound⟩
    exact choose_label n cols p ((widths_iff _ _ p.1).mpr bound)

/-- On rows of a partition of b the test depends only on its largest part. -/
theorem admissible_rows (n b : Nat) {rows : List Nat} (p : Partition rows) (hb : rows.sum = b) :
    (∃ a : Label, Valid n a ∧ columns a = conjugate rows ∧ 0 < (census n a).cycles) ↔
    2*b < n + rows.headD 0 := by
  rw [admissible, conjugate_sum p, conjugate_length, hb]
  exact and_iff_right (conjugate_partition rows)

end PrimeGeometry.Layers
