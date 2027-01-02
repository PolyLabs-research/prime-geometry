module

public import OverlapGrowing

/-!
# Heights at three times a power of two

Each positive level k+1 occurs at the first integer strictly above exp k.
Taking k+1 = 3·2ⁿ therefore gives arbitrarily large heights in that family.
-/

public section

namespace PrimeGeometry.Layers

open Real

/-- The first integer strictly above exp k already attains level k+1. -/
theorem overlapLevel_exp_succ (k : ℕ) :
    overlapLevel (⌊exp (k:ℝ)⌋₊ + 1) = k + 1 := by
  let m := ⌊exp (k:ℝ)⌋₊ + 1
  have hl : exp (k:ℝ) < m := by simpa [m] using Nat.lt_floor_add_one (exp (k:ℝ))
  have hm : 0 < (m:ℝ) := (exp_pos _).trans hl
  have hu : (m:ℝ) ≤ exp (k:ℝ) + 1 := by
    simpa [m] using add_le_add_left (Nat.floor_le (exp_pos (k:ℝ)).le) 1
  have hlo := (le_log_iff_exp_le hm).mpr hl.le
  have hhi : log (m:ℝ) < k + 1 := by
    rw [log_lt_iff_lt_exp hm, exp_add]
    have h1 : 1 ≤ exp (k:ℝ) := one_le_exp (Nat.cast_nonneg _)
    nlinarith only [hu, h1, add_one_lt_exp (one_ne_zero (α := ℝ))]
  exact congrArg (· + 1) ((Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hlo)).mpr ⟨hlo, hhi⟩)

/-- Levels 3·2ⁿ with n positive occur above every prescribed height. -/
theorem class_heights (M : ℕ) :
    ∃ m n s : ℕ, M ≤ m ∧ s = 2^n ∧ 2 ≤ s ∧ overlapLevel m = 3*s := by
  let s : ℕ := 2^(M+1)
  let k : ℕ := 3*s - 1
  have hs : M+1 < s := Nat.lt_two_pow_self
  have hk : k+1 = 3*s := by unfold k; omega
  refine ⟨⌊exp (k:ℝ)⌋₊ + 1, M+1, s, ?_, rfl, by omega, (overlapLevel_exp_succ k).trans hk⟩
  have hl : (M:ℝ) ≤ (k:ℝ) + 1 := by exact_mod_cast (show M ≤ k+1 by omega)
  exact (Nat.le_floor (hl.trans (add_one_le_exp _))).trans (Nat.le_succ _)

end PrimeGeometry.Layers
