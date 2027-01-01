module

public import CombinedCore
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reaching large binary levels

For every constant D there is a height with L a power of two and
m > D L⁴. This uses only the fifth term of the exponential series.
-/

public section

namespace PrimeGeometry.Layers

open Real

private theorem level_witness (l : ℕ) (hl : 2 ≤ l) :
    ∃ m : ℕ, overlapLevel m = l ∧ (l:ℝ)^5 < 3840 * m := by
  let x : ℝ := (l:ℝ) - 1
  let m : ℕ := ⌊exp x⌋₊ + 1
  have h : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hx : 0 ≤ x := by unfold x; linarith
  have he : exp x < m := by simpa [m] using Nat.lt_floor_add_one (exp x)
  have hu : (m:ℝ) ≤ exp x + 1 := by
    simpa [m] using add_le_add_left (Nat.floor_le (exp_pos x).le) 1
  have h1 : 1 ≤ exp x := by linarith only [hx, add_one_le_exp x]
  have hm : 0 < (m:ℝ) := (exp_pos x).trans he
  have hm' : x ≤ log (m:ℝ) := (le_log_iff_exp_le hm).mpr he.le
  have hm'' : log (m:ℝ) < x+1 := by
    rw [log_lt_iff_lt_exp hm, exp_add]
    nlinarith only [hu, h1, exp_one_gt_d9]
  refine ⟨m, ?_, ?_⟩
  · have hf : ⌊log (m:ℝ)⌋₊ = l-1 := by
      apply (Nat.floor_eq_iff (hx.trans hm')).mpr
      rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
      exact ⟨hm', hm''⟩
    unfold overlapLevel
    rw [hf]
    omega
  · have hp := pow_div_factorial_le_exp x hx 5
    norm_num [Nat.factorial] at hp
    have hlx : (l:ℝ)/2 ≤ x := by unfold x; linarith
    have hd := pow_le_pow_left₀ (by positivity : 0 ≤ (l:ℝ)/2) hlx 5
    linarith only [hp,hd,he]

/-- Binary levels occur at heights exceeding any fixed multiple of their fourth power. -/
theorem large_dyadic_level (D : ℝ) :
    ∃ m t : ℕ, overlapLevel m = 2^(t+1) ∧ D * (overlapLevel m:ℝ)^4 < m := by
  obtain ⟨t,ht⟩ := exists_nat_gt (3840 * D)
  let l : ℕ := 2^(t+1)
  have ht' : t+1 < l := Nat.lt_two_pow_self
  obtain ⟨m,hm,he⟩ := level_witness l (by omega)
  refine ⟨m,t,hm,?_⟩
  rw [hm]
  have hd : 3840 * D < (l:ℝ) := ht.trans (by exact_mod_cast show t < l by omega)
  have hl : 0 < (l:ℝ) := by exact_mod_cast show 0 < l by omega
  linarith only [he,mul_lt_mul_of_pos_right hd (pow_pos hl 4)]

end PrimeGeometry.Layers
