module

public import NestSharp
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Centering the factorial sum at the real quotient

Subtracting the real argument in each smaller prime-power error produces
a harmonic sum. The constant 1 + γ cancels the linear drift. Between
consecutive integer arguments the remaining block drops by at most one
harmonic number, so its magnitude is logarithmic throughout the cell.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real

/-- Only the factorial, harmonic number and count use integer division.
The multiplier of the harmonic number retains the fractional part. -/
noncomputable def directBlock (n d : ℕ) : ℝ :=
  log (((n/d).factorial : ℕ) : ℝ) - (n:ℝ)/d * (harmonic (n/d) : ℝ) +
    (1 + eulerMascheroniConstant) * ((n/d:ℕ):ℝ)

private noncomputable def integerBlock (k : ℕ) : ℝ :=
  log (k.factorial : ℝ) - (k:ℝ) * harmonic k + (1 + eulerMascheroniConstant) * k

private theorem integerBlock_step (k : ℕ) :
    integerBlock (k+1) = integerBlock k +
      (log ((k:ℝ)+1) - harmonic k + eulerMascheroniConstant) := by
  have hp : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  unfold integerBlock
  rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) hp,
    harmonic_succ, Rat.cast_add, Rat.cast_inv]
  push_cast
  rw [mul_add ((k:ℝ)+1), mul_inv_cancel₀ (by positivity)]
  ring

/-- At integer arguments the increments lie between zero and the
corresponding logarithm increments, starting at value γ for k = 1. -/
private theorem integerBlock_range (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ integerBlock k ∧ integerBlock k ≤ log (k:ℝ) + eulerMascheroniConstant := by
  induction k,hk using Nat.le_induction with
  | base =>
    have h := one_half_lt_eulerMascheroniConstant
    norm_num [integerBlock]
    linarith
  | succ k hk ih =>
    have lo := eulerMascheroniSeq_lt_eulerMascheroniConstant k
    have hi := eulerMascheroniConstant_lt_eulerMascheroniSeq' k
    rw [eulerMascheroniSeq] at lo
    rw [eulerMascheroniSeq', ite_eq_right (show k ≠ 0 by omega)] at hi
    rw [integerBlock_step, Nat.cast_add_one]
    constructor <;> linarith

private theorem direct_block_cell (n d : ℕ) (hd : 1 ≤ d) :
    |directBlock n d| ≤ (harmonic (n/d) : ℝ) := by
  let k := n/d
  by_cases hk : k = 0
  · change n/d = 0 at hk
    simp [directBlock,hk]
  have hh := eulerMascheroniConstant_lt_eulerMascheroniSeq' k
  rw [eulerMascheroniSeq', ite_eq_right hk] at hh
  obtain ⟨h₀,h₁⟩ := integerBlock_range k (Nat.one_le_iff_ne_zero.mpr hk)
  have hH : 0 ≤ (harmonic k : ℝ) := by linarith
  have hlo : (k:ℝ) ≤ (n:ℝ)/d := Nat.cast_div_le
  have hhi : (n:ℝ)/d < (k:ℝ)+1 := by
    rw [div_lt_iff₀ (by positivity),add_mul,one_mul]
    exact_mod_cast Nat.lt_div_mul_add hd
  have he : directBlock n d = integerBlock k - ((n:ℝ)/d-k) * harmonic k := by
    unfold directBlock integerBlock k
    ring
  rw [he,abs_le]
  change -(harmonic k:ℝ) ≤ _ ∧ _ ≤ (harmonic k:ℝ)
  constructor <;> linarith [mul_le_mul_of_nonneg_right hlo hH,
    mul_le_mul_of_nonneg_right hhi.le hH]

/-- Uniform estimate including the empty blocks when d exceeds n. -/
theorem direct_block_bound (n d : ℕ) (hd : 1 ≤ d) :
    |directBlock n d| ≤ 1 + log (n:ℝ) := by
  refine (direct_block_cell n d hd).trans ?_
  by_cases h : n/d = 0
  · simpa [h] using (show 0 ≤ 1 + log (n:ℝ) by linarith [log_natCast_nonneg n])
  exact (harmonic_le_one_add_log (n/d)).trans
    (add_le_add_right (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.div_le_self n d))) _)

end PrimeGeometry.Layers
