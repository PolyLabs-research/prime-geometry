module

public import UpperPairs

/-!
# Folding a run of offsets into one half-period

At width u, every offset in the second half of a period cancels its
partner in the first. An arbitrary run from offset one therefore
reduces to a single interval contained in the first u offsets.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- Offsets left in the first half-period after cancelling partners. -/
noncomputable def foldHits (u x : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ y ∈ Ioc (x%(2*u) - u) (min (x%(2*u)) u), f y

/-- A sign flip after u steps folds any prefix into the first u terms. -/
theorem sum_foldHits (u x : ℕ) (hu : 1 ≤ u) (f : ℕ → ℝ)
    (hf : ∀ y : ℕ, 1 ≤ y → f (y+u) = - f y) :
    (∑ y ∈ Ioc 0 x, f y) = foldHits u x f := by
  let S := fun n : ℕ => ∑ y ∈ Ioc 0 n, f y
  have flip (n : ℕ) : S (n+u) = S u - S n := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      unfold S at ih ⊢
      rw [Nat.succ_add, sum_Ioc_succ_top (Nat.zero_le _), ih,
        sum_Ioc_succ_top (Nat.zero_le n), Nat.add_right_comm n u 1, hf _ (Nat.succ_pos _)]
      ring
  have period (n k : ℕ) : S (n + 2*u*k) = S n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, show n + (2*u*k + 2*u) = n + 2*u*k + u + u by omega,
        flip, flip, sub_sub_cancel, ih]
  change S x = _
  have h := period (x%(2*u)) (x/(2*u))
  rw [Nat.mod_add_div] at h
  rw [h, foldHits]
  set r := x%(2*u)
  by_cases hr : r ≤ u
  · rw [min_eq_left hr, Nat.sub_eq_zero_of_le hr]
  have hlt : r < 2*u := Nat.mod_lt _ (by omega)
  have hs : S r = S u - S (r-u) := by
    simpa only [Nat.sub_add_cancel (le_of_not_ge hr)] using flip (r-u)
  rw [min_eq_right (le_of_not_ge hr), hs]
  unfold S
  rw [← sum_Ioc_consecutive f (Nat.zero_le (r-u)) (by omega : r-u ≤ u), add_sub_cancel_left]

/-- The folded interval works for any real profile on positive quotients. -/
theorem upperAtom_fold (z : ℕ → ℝ) (A b u x : ℕ) (hA : 1 ≤ A) (hu : 1 ≤ u) :
    (∑ y ∈ Ioc 0 x, upperAtom z A b u y) = foldHits u x (upperAtom z A b u) := by
  apply sum_foldHits u x hu
  intro y _
  unfold upperAtom
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [Nat.add_comm y u, ← Nat.add_assoc, dilatedSign_shift u t y
    (hA.trans (mem_Ico.mp ht).1) hu, neg_mul]

end PrimeGeometry.Layers
