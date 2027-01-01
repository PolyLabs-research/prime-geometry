module

public import StripCriterion
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Only the first few pairs can matter

The two bands of a pair are adjacent and different pairs have disjoint
interiors. Bound the absolute cost of every omitted pair by the total
variation of the log staircase plus the variation of the straight line.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset

/-- The signed difference in growth between the two adjacent intervals. -/
noncomputable def bandPair (n r : ℕ) : ℝ :=
  2 * stairError (n / (4*r)) - stairError (n / (4*r-1)) - stairError (n / (4*r+1))

private noncomputable def variation (j : ℕ) : ℝ := log (stairPeriod j) + 3*j

private theorem variation_nonneg (j : ℕ) : 0 ≤ variation j :=
  add_nonneg (log_natCast_nonneg _) (by positivity)

private theorem variation_bound (j : ℕ) : variation j ≤ 21 * (j : ℝ) := by
  have h₁ := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) j)
  have h₂ := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) (2*j))
  have h := staircase_psi j
  have hl : log 4 ≤ 2 := by
    have hlog := log_pow 2 2
    norm_num at hlog
    linarith [log_two_lt_d9]
  push_cast at h₂ h
  unfold variation
  linarith [log_natCast_nonneg (stairLoss j),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) j)]

private theorem variation_mono : Monotone variation := by
  intro a b hab
  exact add_le_add (stairLog_mono hab)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (by norm_num))

private theorem error_change {a b : ℕ} (hab : a ≤ b) :
    |stairError b - stairError a| ≤ variation b - variation a := by
  have h : log (stairPeriod a) ≤ log (stairPeriod b) := stairLog_mono hab
  have h' : (a : ℝ) ≤ b := by exact_mod_cast hab
  unfold variation stairError
  rw [abs_le]
  constructor <;> linarith

private theorem pair_le_variation (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    |bandPair n r| ≤ variation (n/(4*r-1)) - variation (n/(4*(r+1)-1)) := by
  have ha : n/(4*r+1) ≤ n/(4*r) := Nat.div_le_div_left (by omega) (by omega)
  have hb : n/(4*r) ≤ n/(4*r-1) := Nat.div_le_div_left (by omega) (by omega)
  have hc : n/(4*(r+1)-1) ≤ n/(4*r+1) := Nat.div_le_div_left (by omega) (by omega)
  unfold bandPair
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (error_change ha), abs_le.mp (error_change hb),
    variation_mono hc]

/-- The discarded terms have small total absolute value. This step
requires no cancellation and works for every cutoff K. -/
theorem band_tail {K n : ℕ} (hk : K ≤ n) :
    ∑ r ∈ Ioc K n, |bandPair n r| ≤ 21 * (↑(n/(4*K+3) : ℕ) : ℝ) := by
  let V (r : ℕ) := variation (n/(4*r-1))
  have he : Ioc K n = Ico (K+1) (n+1) := by ext i; simp
  rw [he]
  calc
    _ ≤ ∑ r ∈ Ico (K+1) (n+1), ((-V (r+1)) - (-V r)) := by
      apply sum_le_sum
      intro r hr
      have := (mem_Ico.mp hr).1
      rw [neg_sub_neg]
      exact pair_le_variation n (by omega)
    _ = -V (n+1) - (-V (K+1)) := sum_Ico_sub (fun r => -V r) (by omega)
    _ ≤ V (K+1) := by
      have h : 0 ≤ V (n+1) := variation_nonneg _
      linarith
    _ ≤ _ := by
      unfold V
      rw [show 4*(K+1)-1 = 4*K+3 by omega]
      exact variation_bound _

/-- At height m² keep only the first floor(m/4) pairs. -/
noncomputable def shortPairs (m : ℕ) : ℝ :=
  ∑ r ∈ Ioc 0 (m/4), bandPair (m^2) r

theorem shortPairs_error (m : ℕ) :
    |pairedRows (m^2) - shortPairs m| ≤ 21 * (m : ℝ) := by
  have h : m/4 ≤ m^2 := by nlinarith [Nat.div_le_self m 4, Nat.le_self_pow (by decide : 2 ≠ 0) m]
  have hr : m^2/(4*(m/4)+3) ≤ m :=
    Nat.div_le_of_le_mul (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))
  rw [pairedRows_eq]
  change |(∑ r ∈ Ioc 0 (m^2), bandPair (m^2) r) -
    (∑ r ∈ Ioc 0 (m/4), bandPair (m^2) r)| ≤ _
  rw [← sum_Ioc_consecutive _ (Nat.zero_le (m/4)) h, add_sub_cancel_left]
  exact (abs_sum_le_sum_abs _ _).trans ((band_tail h).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by norm_num)))

/-- Only the signed sum of these first pairs needs control. No bound
on the sum of their absolute values is assumed. -/
theorem shortPairs_iff_RH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
      |shortPairs m| ≤ C * (m * log (m : ℝ)^2)) ↔ RiemannHypothesis := by
  have hd (m : ℕ) (hm : 2 ≤ m) :
      |pairedRows (m^2) - shortPairs m| ≤ 84 * (m * log (m : ℝ)^2) := by
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hl : 1/2 ≤ log (m : ℝ) := by linarith [log_two_gt_d9, log_le_log (by norm_num) hm']
    have hs : 1/4 ≤ log (m : ℝ)^2 := by nlinarith
    linarith [shortPairs_error m, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)]
  rw [← paired_squares_iff_RH]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C+84, by positivity, fun m hm => ?_⟩
    linarith [(abs_sub_abs_le_abs_sub _ _).trans (hd m hm), h m hm]
  · rintro ⟨C,hC,h⟩
    refine ⟨C+84, by positivity, fun m hm => ?_⟩
    have ht := hd m hm
    rw [abs_sub_comm] at ht
    linarith [(abs_sub_abs_le_abs_sub _ _).trans ht, h m hm]

end PrimeGeometry.Layers
