import SquareOffsets
import Visibility

/-!
# Overlapping intervals and a single changing candidate

In a fixed coefficient order, the sole candidate whose divisor moves
has to beat every rival at the same width on the cheaper side.
-/

namespace PrimeGeometry.Layers.Visibility

variable {k : Nat}

theorem wins_unique {d : Fin k → Nat} {i j : Fin k} (a : Wins d i) (b : Wins d j) :
    i = j := by
  have x := a j
  have y := b i
  apply Fin.ext
  omega

/-- Exact test including ties. The same width must work for every rival. -/
theorem one_change_iff (d : Nat → Fin k → Nat) (w : Nat → Fin k)
    (wins : ∀ n, Wins (d n) (w n)) (t : Nat) (i : Fin k)
    (fixed : ∀ n j, j ≠ i → d (n+t) j = d n j) :
    (∃ n, label d w n ≠ label d w (n+t)) ↔
    ∃ n, (d n i < d (n+t) i ∧ Wins (d n) i) ∨
         (d (n+t) i < d n i ∧ Wins (d (n+t)) i) := by
  apply exists_congr
  intro n
  rw [label, label, changed_iff (wins n) (wins (n+t))]
  constructor
  · rintro (h|h)
    · have e : w n = i := by
        apply Classical.byContradiction
        intro ne
        exact (Nat.ne_of_lt h) (fixed n _ ne).symm
      exact Or.inl ⟨e ▸ h, e ▸ wins n⟩
    · have e : w (n+t) = i := by
        apply Classical.byContradiction
        intro ne
        exact (Nat.ne_of_lt h) (fixed n _ ne)
      exact Or.inr ⟨e ▸ h, e ▸ wins (n+t)⟩
  · rintro (⟨h,win⟩|⟨h,win⟩)
    · exact Or.inl ((wins_unique win (wins n)) ▸ h)
    · exact Or.inr ((wins_unique win (wins (n+t))) ▸ h)

/-- One strict defeat at each cheaper endpoint rules out any label change. -/
theorem blocked (d : Nat → Fin k → Nat) (w : Nat → Fin k)
    (wins : ∀ n, Wins (d n) (w n)) (t : Nat) (i : Fin k)
    (fixed : ∀ n j, j ≠ i → d (n+t) j = d n j)
    (left : ∀ n, d n i < d (n+t) i → ∃ j, d n j < d n i)
    (right : ∀ n, d (n+t) i < d n i → ∃ j, d (n+t) j < d (n+t) i) :
    ∀ n, label d w (n+t) = label d w n := by
  intro n
  apply Classical.byContradiction
  intro ne
  obtain ⟨m, (⟨lt,win⟩|⟨lt,win⟩)⟩ :=
    (one_change_iff d w wins t i fixed).mp ⟨n,Ne.symm ne⟩
  · obtain ⟨j,h⟩ := left m lt
    exact (Nat.not_lt_of_ge (win j).1) h
  · obtain ⟨j,h⟩ := right m lt
    exact (Nat.not_lt_of_ge (win j).1) h

end PrimeGeometry.Layers.Visibility

namespace PrimeGeometry.Squares

/-- At 26 the changing candidate meets each individual interval,
    even those at the two extreme centres. -/
theorem meets_every_26 (h v : List Nat) (cost : h.sum + v.sum = 5) :
    ∃ i, i ≤ 6 ∧ offset 6 h v i + i^2 = 36 + 2*v.sum ∧
      offset 6 [1,1] [1,1,1] i + i^2 = 42 := by
  let i := max 1 h.sum
  have low : 1 ≤ i := Nat.le_max_left _ _
  have left : h.sum ≤ i := Nat.le_max_right _ _
  have right : i+v.sum ≤ 6 := by unfold i; omega
  have high : i ≤ 5 := by unfold i; omega
  refine ⟨i, by omega, ?_, ?_⟩
  · apply (offset_aligned (h := h) (v := v) (k := 6) (by omega) (by omega : i ≤ 6)).mpr
    exact (centre_iff (by omega : h.sum+v.sum ≤ 6)).mpr ⟨left,right⟩ h v rfl rfl
  · apply (offset_aligned (h := [1,1]) (v := [1,1,1]) (k := 6) (by decide) (by omega : i ≤ 6)).mpr
    apply (aligned_iff (by decide)).mpr
    simp <;> omega

end PrimeGeometry.Squares
