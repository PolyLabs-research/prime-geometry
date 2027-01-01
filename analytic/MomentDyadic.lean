module

public import PairMoment
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Decomposing the weighted second moment by powers of two -/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset

/-- Retain indices in [R, 2R) up to the square-height cutoff. -/
def blockIndices (m R : ℕ) := (Ioc 0 (m/4)).filter (fun r => R ≤ r ∧ r < 2*R)

noncomputable def blockMoment (m R : ℕ) : ℝ :=
  ∑ r ∈ blockIndices m R, r * bandPair (m^2) r ^ 2

theorem blockMoment_nonneg (m R : ℕ) : 0 ≤ blockMoment m R := by
  unfold blockMoment
  positivity

/-- A row r belongs to exactly one block, the one starting at 2^⌊log₂ r⌋. -/
theorem sum_blockIndices (m : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ Ioc 0 (m/4), f r =
      ∑ i ∈ range (Nat.log 2 m + 1), ∑ r ∈ blockIndices m (2^i), f r := by
  simp only [blockIndices, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨hr₀,hr₁⟩ := mem_Ioc.mp hr
  have hm : Nat.log 2 r ∈ range (Nat.log 2 m + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
  rw [sum_eq_single_of_mem _ hm]
  · have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
    rw [Nat.pow_succ'] at hhi
    rw [ite_eq_left (And.intro (Nat.pow_log_le_self 2 hr₀.ne') hhi)]
  · intro i _ hi
    apply ite_eq_right
    rintro ⟨h₁,h₂⟩
    rw [← Nat.pow_succ'] at h₂
    exact hi (Nat.log_eq_of_pow_le_of_lt_pow h₁ h₂).symm

theorem pairMoment_blocks (m : ℕ) :
    pairMoment m = ∑ i ∈ range (Nat.log 2 m + 1), blockMoment m (2^i) :=
  sum_blockIndices m (fun r => r * bandPair (m^2) r ^ 2)

theorem block_count_le {m : ℕ} (hm : 2 ≤ m) :
    ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ 3 * log (m : ℝ) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : (2 : ℝ)^(Nat.log 2 m) ≤ m := by
    exact_mod_cast Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
  have h := log_le_log (by positivity) hl
  rw [log_pow] at h
  push_cast
  have h₂ : 2 / 3 ≤ log 2 := by linarith [log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (Nat.log 2 m)),
    log_le_log (by norm_num) hm']

/-- Summing the same estimate across all blocks costs a single logarithm. -/
theorem RH_of_blockMoment {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m i : ℕ, 2 ≤ m → blockMoment m (2^i) ≤ C * ((m : ℝ)^2 * log (m : ℝ)^2)) :
    RiemannHypothesis := by
  apply RH_of_pairMoment (C := 3*C) (by positivity)
  intro m hm
  rw [pairMoment_blocks]
  calc
    _ ≤ ∑ _i ∈ range (Nat.log 2 m + 1), C * ((m : ℝ)^2 * log (m : ℝ)^2) :=
      sum_le_sum fun i _ => h m i hm
    _ ≤ (3 * log (m : ℝ)) * (C * ((m : ℝ)^2 * log (m : ℝ)^2)) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (block_count_le hm) (by positivity)
    _ = _ := by ring

end PrimeGeometry.Layers
