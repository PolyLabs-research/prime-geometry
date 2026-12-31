import GrowthBase

/-!
# Upper bound for the longest turn period

A strict drop from one column height to the next allows up to one
factor of the queue width in the period. At equal heights the pattern
has no marks, so it contributes no such factor. The number of drops
is bounded by the cost of the staircase of that size.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Patterns PrimeGeometry.Stride

theorem degree_le_top (n : Nat) (a : Label) (ha : Valid n a) : degree a ≤ top a := by
  induction a generalizing n with
  | nil => exact Nat.le_refl 0
  | cons p a ih =>
    obtain ⟨H,d⟩ := p
    obtain ⟨_,_,order,_,tail⟩ := ha
    have old := ih _ tail
    rw [degree]
    change _ ≤ H
    split <;> omega

/-- Each new distinct positive height costs at least the next step of
    the staircase. -/
theorem degree_bound (n : Nat) (a : Label) (ha : Valid n a) :
    degree a * (degree a + 1) ≤ 2 * (columns a).sum := by
  induction a generalizing n with
  | nil => exact Nat.le_refl 0
  | cons p a ih =>
    obtain ⟨H,d⟩ := p
    obtain ⟨_,_,_,_,tail⟩ := ha
    have old := ih _ tail
    rw [degree]
    change _ ≤ 2 * (H + (columns a).sum)
    split
    · have le := degree_le_top _ a tail
      rw [Nat.succ_mul, Nat.mul_succ (degree a) (degree a + 1)]
      omega
    · rw [Nat.add_zero]; omega

private theorem no_marks (m : List Nat) (hs : m.sum = 0) :
    m = List.replicate m.length 0 := by
  induction m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.sum_cons] at hs
    rw [List.length_cons, List.replicate_succ]
    rw [List.cons.injEq]
    exact ⟨by omega,ih (by omega)⟩

/-- The only possible least gap period for an empty marking is one. -/
theorem zero_gap_period (h d : Nat) (hh : 0 < h) (div : d ∣ h)
    (pos : 0 < indexedCount h 0 d) : d = 1 := by
  rw [indexedCount_eq _ _ _ hh div] at pos
  obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
  obtain ⟨len,hs,per⟩ := (mem_exactPatterns _ _ _ _ (Nat.pos_of_dvd_of_pos div hh)).mp hm
  apply Nat.eq_one_of_dvd_one
  apply (per 1).mp
  change rot m = m
  rw [no_marks _ hs, len]
  cases h with
  | zero => contradiction
  | succ h =>
    rw [List.replicate_succ]
    change List.replicate h 0 ++ [0] = 0 :: List.replicate h 0
    rw [← List.replicate_succ', List.replicate_succ]

end PrimeGeometry.Layers
