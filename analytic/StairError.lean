module

public import StairBalanced
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# How much the staircase misses

Compare the LCM of the nonadjacent square differences with the product of
the ordinary LCMs through k and 2k. Each missing prime occurs once, and
two distinct missing primes cannot have the same exponent at height k.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- The exact integer correction for the two ordinary LCMs. -/
def stairLoss (k : ℕ) : ℕ :=
  Nat.lcmUpto k * Nat.lcmUpto (2*k) / stairPeriod k

theorem stairPeriod_mul_loss (k : ℕ) :
    stairPeriod k * stairLoss k = Nat.lcmUpto k * Nat.lcmUpto (2*k) :=
  Nat.mul_div_cancel' (stairPeriod_dvd k)

theorem stairLoss_ne_zero (k : ℕ) : stairLoss k ≠ 0 := by
  have h := mul_ne_zero (Nat.lcmUpto_ne_zero k) (Nat.lcmUpto_ne_zero (2*k))
  rw [← stairPeriod_mul_loss] at h
  exact right_ne_zero_of_mul h

theorem stair_valuations {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (stairPeriod k).factorization p + (stairLoss k).factorization p =
      p.log k + p.log (2*k) := by
  have h := congrArg (fun n : ℕ => n.factorization p) (stairPeriod_mul_loss k)
  simp only [Nat.factorization_mul (stairPeriod_ne_zero _) (stairLoss_ne_zero _),
    Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.lcmUpto_ne_zero _),
    Finsupp.add_apply, Nat.factorization_lcmUpto _ hp] at h
  exact h

private theorem log_double_le {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) :
    p.log (2*k) ≤ p.log k + 1 := by
  have h := Nat.log_mono_right (b := p) (Nat.mul_le_mul_right k hp.two_le)
  rwa [mul_comm p k, Nat.log_mul_base hp.one_lt (by omega : k ≠ 0)] at h

/-- The two equal sides p^t and p^t can always be used when t is positive. -/
theorem stair_square_floor {p k : ℕ} (hp : p.Prime) :
    p.log k + p.log k ≤ (stairPeriod k).factorization p := by
  by_cases h : p.log k = 0
  · simp [h]
  have hl := (Nat.log_pos_iff.mp (Nat.pos_of_ne_zero h)).1
  rw [← hp.pow_dvd_iff_le_factorization (stairPeriod_ne_zero k),
    balanced_even_iff hp (Nat.pos_of_ne_zero h)]
  exact Nat.pow_log_le_self _ (by have := hp.pos; omega)

/-- A missing prime occurs once and its next power is reached at 2k. -/
theorem loss_exponent {k p : ℕ} (hk : 2 ≤ k) (hm : p ∈ (stairLoss k).primeFactors) :
    (stairLoss k).factorization p = 1 ∧ p.log (2*k) = p.log k + 1 ∧
    (stairPeriod k).factorization p = p.log k + p.log k := by
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hm
  have hv := (hp.pow_dvd_iff_le_factorization hn (k := 1)).mp (by simpa using hd)
  have := stair_valuations hp k
  have := stair_square_floor (k := k) hp
  have := log_double_le hk hp
  omega

/-- At positive depth the correction is present precisely when the larger
LCM reaches the next power but the paired sides cannot yet fit. -/
theorem loss_window_iff {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (ht : p.log k ≠ 0) :
    p ∈ (stairLoss k).primeFactors ↔
      p^(p.log k + 1) ≤ 2*k ∧ 2*k < (p+1)*p^(p.log k) := by
  have hf := balanced_odd_iff (k := k) hp (Nat.pos_of_ne_zero ht)
  rw [hp.pow_dvd_iff_le_factorization (stairPeriod_ne_zero k)] at hf
  rw [← Nat.le_log_iff_pow_le hp.one_lt (by omega : 2*k ≠ 0)]
  constructor
  · intro hm
    have := loss_exponent hk hm
    omega
  · intro hw
    have := stair_valuations hp k
    apply hp.mem_primeFactors _ (stairLoss_ne_zero k)
    have h : p^1 ∣ stairLoss k :=
      (hp.pow_dvd_iff_le_factorization (stairLoss_ne_zero k)).mpr (by omega)
    simpa using h

/-- At depth zero only the last odd integer can be absent. -/
theorem loss_endpoint {k p : ℕ} (hk : 2 ≤ k) (hm : p ∈ (stairLoss k).primeFactors)
    (ht : p.log k = 0) : p = 2*k-1 := by
  have hp := (Nat.mem_primeFactors.mp hm).1
  obtain ⟨_, hlog, hval⟩ := loss_exponent hk hm
  have hu := Nat.log_pos_iff.mp (by omega : 0 < p.log (2*k))
  have hl := (Nat.log_eq_zero_iff.mp ht).resolve_right (by have := hp.one_lt; omega)
  have := hp.eq_two_or_odd
  by_cases hk3 : 3 ≤ k
  · have hnd : ¬ p ∣ stairPeriod k := by
      intro hd
      have := (hp.pow_dvd_iff_le_factorization (stairPeriod_ne_zero k) (k := 1)).mp
        (by simpa using hd)
      omega
    rw [prime_dvd_stairPeriod hp hk3] at hnd
    omega
  · omega

/-- Positive depths pin the missing prime to a unique integer.
If p < q shared the same depth t then (p+1)*p^t ≤ q^(t+1). -/
private theorem loss_not_lt {p q k : ℕ} (hk : 2 ≤ k)
    (hp : p ∈ (stairLoss k).primeFactors) (hq : q ∈ (stairLoss k).primeFactors)
    (ht : p.log k = q.log k) : ¬ p < q := by
  intro h
  by_cases hz : p.log k = 0
  · have := loss_endpoint hk hp hz
    have := loss_endpoint hk hq (ht.symm.trans hz)
    omega
  have hu := ((loss_window_iff hk (Nat.mem_primeFactors.mp hp).1 hz).mp hp).2
  have hl := ((loss_window_iff hk (Nat.mem_primeFactors.mp hq).1
    (ht ▸ hz)).mp hq).1
  rw [← ht, pow_succ'] at hl
  exact hu.not_ge ((Nat.mul_le_mul h (Nat.pow_le_pow_left h.le _)).trans hl)

/-- At most one missing prime for each possible depth, including zero. -/
theorem loss_count {k : ℕ} (hk : 2 ≤ k) :
    (stairLoss k).primeFactors.card ≤ Nat.log 2 k + 1 := by
  have hi : Set.InjOn (fun p : ℕ => p.log k) ↑(stairLoss k).primeFactors := by
    intro p hp q hq ht
    exact le_antisymm (le_of_not_gt (loss_not_lt hk hq hp ht.symm))
      (le_of_not_gt (loss_not_lt hk hp hq ht))
  simpa using card_le_card_of_injOn (t := range (Nat.log 2 k + 1)) _ (by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_anti_left (by decide) (Nat.mem_primeFactors.mp hp).1.two_le))) hi

theorem loss_product {k : ℕ} (hk : 2 ≤ k) :
    stairLoss k = ∏ p ∈ (stairLoss k).primeFactors, p := by
  refine (Nat.prod_primeFactors_pow_factorization (stairLoss_ne_zero k)).trans ?_
  exact prod_congr rfl fun p hp => by rw [(loss_exponent hk hp).1, pow_one]

theorem loss_le_pow {k : ℕ} (hk : 2 ≤ k) :
    stairLoss k ≤ (2*k)^(Nat.log 2 k + 1) := by
  calc
    _ = ∏ p ∈ (stairLoss k).primeFactors, p := loss_product hk
    _ ≤ (2*k)^(stairLoss k).primeFactors.card := by
      apply prod_le_pow_card
      intro p hm
      have := (loss_exponent hk hm).2.1
      exact (Nat.log_pos_iff.mp (by omega : 0 < p.log (2*k))).1
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (loss_count hk)

open Real

/-- An exact two-scale identity. The correction has a fixed sign. -/
theorem staircase_psi (k : ℕ) :
    log (stairPeriod k) + log (stairLoss k) =
      Chebyshev.psi k + Chebyshev.psi ↑(2*k : ℕ) := by
  rw [Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi_eq_log_lcmUpto,
    ← log_mul (Nat.cast_ne_zero.mpr (stairPeriod_ne_zero k))
      (Nat.cast_ne_zero.mpr (stairLoss_ne_zero k)), ← Nat.cast_mul, stairPeriod_mul_loss,
    Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero (2*k)))]

/-- A quantitative bound for the correction, also valid at the first height k = 2. -/
theorem log_loss_le {k : ℕ} (hk : 2 ≤ k) :
    log (stairLoss k) ≤ ((Nat.log 2 k : ℝ) + 1) * log (2*(k : ℝ)) := by
  have h := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (stairLoss_ne_zero k)))
    (Nat.cast_le (α := ℝ) |>.mpr (loss_le_pow hk))
  push_cast at h
  rw [log_pow] at h
  simpa using h

/-- An upper bound in terms of a single logarithm. -/
theorem log_loss_mul_log_two {k : ℕ} (hk : 2 ≤ k) :
    log (stairLoss k) * log 2 ≤ log (2*(k : ℝ))^2 := by
  have hd := log_le_log (x := (2 : ℝ)^(Nat.log 2 k)) (by positivity)
    (show (2 : ℝ)^(Nat.log 2 k) ≤ (k : ℝ) by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0))
  rw [log_pow] at hd
  have ha : ((Nat.log 2 k : ℝ) + 1) * log 2 ≤ log (2*(k : ℝ)) := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (log_loss_le hk) (log_nonneg (by norm_num))
    _ = ((Nat.log 2 k : ℝ) + 1) * log 2 * log (2*(k : ℝ)) := by ring
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right ha (log_nonneg (by linarith))

theorem log_loss_le_log_sq {k : ℕ} (hk : 2 ≤ k) :
    log (stairLoss k) ≤ 6 * log (k : ℝ)^2 := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h := log_loss_mul_log_two hk
  rw [log_mul (by norm_num) (by positivity)] at h
  nlinarith only [h, log_two_gt_d9, log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
    log_le_log (by norm_num) hkr, log_natCast_nonneg (stairLoss k),
    mul_nonneg (sub_nonneg.mpr (log_le_log (by norm_num) hkr))
      (show 0 ≤ 3 * log (k : ℝ) + log 2 by positivity)]

theorem log_loss_le_log_sq_large {k : ℕ} (hk : 8 ≤ k) :
    log (stairLoss k) ≤ 3 * log (k : ℝ)^2 := by
  have hl := log_le_log (by norm_num) (show (2 : ℝ)^3 ≤ k by exact_mod_cast hk)
  rw [log_pow] at hl
  norm_num at hl
  have h := log_loss_mul_log_two (by omega : 2 ≤ k)
  rw [log_mul (by norm_num) (by positivity)] at h
  nlinarith only [h, log_two_gt_d9, log_natCast_nonneg (stairLoss k),
    mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ 7 * log (k : ℝ) + 3 * log 2 by positivity), sq_nonneg (log (k : ℝ))]

/-- The main unconditional estimate. The upper bound measures only the
correction between two number-theoretic expressions, not the fluctuation
around 3k. -/
theorem staircase_psi_error {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ Chebyshev.psi k + Chebyshev.psi ↑(2*k : ℕ) - log (stairPeriod k) ∧
    Chebyshev.psi k + Chebyshev.psi ↑(2*k : ℕ) - log (stairPeriod k) ≤
      6 * log (k : ℝ)^2 := by
  rw [← staircase_psi, add_sub_cancel_left]
  exact ⟨log_natCast_nonneg _, log_loss_le_log_sq hk⟩

end PrimeGeometry.Layers
