module

public import ShiftBarrier

/-!
# A uniform bound on reciprocal prime squares

Keep the term at two exact. For larger integers compare 1/n² with
1/(n-1) - 1/n and telescope.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem reciprocal_square_integer (y : ℕ) (hy : 2 ≤ y) :
    (∑ n ∈ Ioc 1 y, (1:ℝ) / (n:ℝ)^2) ≤ 3/4 - 1/(y:ℝ) := by
  induction y, hy using Nat.le_induction with
  | base => norm_num [show Ioc 1 2 = ({2} : Finset ℕ) by decide]
  | succ y hy ih =>
    have hp : (0:ℝ) < y := by exact_mod_cast show 0 < y by omega
    have ht : 1 / ((y:ℝ)+1)^2 ≤ 1 / (y:ℝ) - 1 / ((y:ℝ)+1) := by
      field_simp
      linarith
    rw [sum_Ioc_succ_top (by omega : 1 ≤ y), Nat.cast_add, Nat.cast_one]
    linarith only [ih, ht]

/-- The same bound holds for every finite initial interval of primes. -/
theorem reciprocal_square_sum (y : ℕ) :
    (∑ p ∈ Nat.primesLE y, (1:ℝ) / (p:ℝ)^2) ≤ 3/4 := by
  have hs : Nat.primesLE y ⊆ Ioc 1 (max 2 y) := by
    intro p hp
    exact mem_Ioc.mpr ⟨Nat.one_lt_of_mem_primesLE hp,
      (Nat.le_of_mem_primesLE hp).trans (le_max_right _ _)⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  exact (reciprocal_square_integer _ (le_max_left 2 y)).trans (sub_le_self _ (by positivity))

end PrimeGeometry.Layers
