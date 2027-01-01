module

public import StairCancellation
public import StairSquares
public import PairedBands

/-! # The residual after removing the odd quotients at two scales -/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset

private theorem oddRows_half (n : ℕ) :
    oddRows (n/2) = ∑ j ∈ Ioc 0 n, if Odd ((n/j)/2) then rowChange j else 0 := by
  unfold oddRows
  have hd (j : ℕ) : n/2/j = n/j/2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm 2 j]
  simp_rw [hd]
  refine sum_subset ?_ ?_
  · intro j hj
    simp only [mem_Ioc] at hj ⊢
    omega
  · intro j hj hl
    simp only [mem_Ioc] at hj hl
    have hu : n/j < 2 := (Nat.div_lt_iff_lt_mul hj.1).mpr (by omega)
    simp [Nat.div_eq_of_lt hu]

/-- The first two binary digits select the rows. The signed correction
subtracts double counts (11) and restores omitted rows (00). -/
theorem paired_split (n : ℕ) :
    stairError n = oddRows n + oddRows (n/2) + pairedRows n := by
  rw [stairError_split, add_assoc]
  congr 1
  rw [oddRows_half, pairedRows, evenRows, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  simp only [rowChange, Nat.even_iff, Nat.odd_iff]
  split_ifs <;> first | omega | ring

/-- No row above one third of n can occur in the signed residual. -/
theorem paired_lower_third (n : ℕ) :
    pairedRows n = ∑ j ∈ Ioc 0 (n/3),
      if (n/j)%4 = 0 then rowChange j else if (n/j)%4 = 3 then -rowChange j else 0 := by
  unfold pairedRows rowChange
  symm
  apply sum_subset
  · intro j hj
    simp only [mem_Ioc] at hj ⊢
    omega
  · intro j hj hl
    simp only [mem_Ioc] at hj hl
    have hu : n/j < 3 := (Nat.div_lt_iff_lt_mul hj.1).mpr (by omega)
    have hp := Nat.div_pos hj.2 hj.1
    split_ifs <;> first | omega | rfl

private theorem weight_mono {a b : ℕ} (hab : a ≤ b) (ha : 1 ≤ a) :
    weight a ≤ weight b := by
  have hm : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact mul_le_mul (sqrt_le_sqrt hm)
    (pow_le_pow_left₀ (log_natCast_nonneg a) (log_le_log (by positivity) hm) 2)
    (sq_nonneg _) (sqrt_nonneg _)

/-- The error of the staircase is the signed sum on the remaining
bands up to an unconditional square-root times log-squared error. -/
theorem paired_error_bound {n : ℕ} (hn : 4 ≤ n) :
    |stairError n - pairedRows n| ≤ 200 * weight n := by
  rw [paired_split, add_sub_cancel_right]
  have hn' : 2 ≤ n/2 := by omega
  have h₁ : |oddRows n| ≤ 100 * weight n := oddRows_bound (by omega)
  have h₂ : |oddRows (n/2)| ≤ 100 * weight (n/2) := oddRows_bound hn'
  have h₃ := weight_mono (Nat.div_le_self n 2) (by omega)
  linarith [abs_add_le (oddRows n) (oddRows (n/2))]

/-- All complete square strips telescope. To bound their accumulated
error we can discard the two controlled sums at n and half n. -/
theorem strips_minus_paired {m : ℕ} (hm : 3 ≤ m) :
    |(∑ i ∈ Ico 3 m, stripChange i) + stairError 9 - pairedRows (m^2)| ≤
      800 * (m * log (m : ℝ)^2) := by
  rw [sum_stripChange hm, show (3:ℕ)^2 = 9 by decide, sub_add_cancel]
  have h := paired_error_bound (by nlinarith : 4 ≤ m^2)
  unfold weight at h
  rw [Nat.cast_pow, sqrt_sq (by positivity), log_pow, Nat.cast_ofNat] at h
  linarith

/-- The remaining signed balance at square heights is equivalent to RH.
The cancellation proved for the other two sums holds without assuming RH. -/
theorem paired_squares_iff_RH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
      |pairedRows (m^2)| ≤ C * (m * log (m : ℝ)^2)) ↔ RiemannHypothesis := by
  have hdiff (m : ℕ) (hm : 2 ≤ m) :
      |(log (stairPeriod (m^2)) - 3 * (m : ℝ)^2) - pairedRows (m^2)| ≤
      800 * (m * log (m : ℝ)^2) := by
    have h := paired_error_bound (by nlinarith : 4 ≤ m^2)
    unfold weight stairError at h
    rw [Nat.cast_pow, sqrt_sq (by positivity), log_pow, Nat.cast_ofNat] at h
    linarith
  rw [← staircase_squares_iff_RH]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C+800, by positivity, fun m hm => ?_⟩
    linarith [(abs_sub_abs_le_abs_sub _ _).trans (hdiff m hm), h m hm]
  · rintro ⟨C,hC,h⟩
    refine ⟨C+800, by positivity, fun m hm => ?_⟩
    have ht := hdiff m hm
    rw [abs_sub_comm] at ht
    linarith [(abs_sub_abs_le_abs_sub _ _).trans ht, h m hm]

end PrimeGeometry.Layers
