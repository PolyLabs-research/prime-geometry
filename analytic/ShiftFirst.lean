module

public import ShiftLimit

/-!
# The first surviving denominator

Between r and 2r all proper divisors are already at most r. Thus the
remaining coefficient is the negative of the next removal weight.
There is a power of two in this interval whose coefficient is nonzero,
and integrality gives a unit lower bound at the first nonzero index.
-/

public section

namespace PrimeGeometry.Layers

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private theorem removalWeight_int (d : ℕ) (hd : 1 ≤ d) :
    ∃ z : ℤ, removalWeight d = (z:ℝ) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [removalWeight_moebius d hd]
    by_cases he : 2 ∣ d
    · obtain ⟨z,hz⟩ := ih (d/2) (by omega) (by omega)
      refine ⟨μ d + 2*z, ?_⟩
      rw [ite_eq_left he, hz]
      push_cast
      rfl
    · exact ⟨μ d, by rw [ite_eq_right he, mul_zero, add_zero]⟩

private theorem removalWeight_two_pow (t : ℕ) :
    removalWeight (2^(t+1)) = (2:ℝ)^t := by
  induction t with
  | zero =>
    have h1 : removalWeight 1 = 1 := by rw [removalWeight, ite_eq_right (by decide : ¬1 < 1)]
    rw [pow_one, removalWeight_moebius _ (by decide), moebius_apply_prime Nat.prime_two]
    norm_num [h1]
  | succ t ih =>
    rw [removalWeight_moebius _ (by positivity), moebius_apply_prime_pow Nat.prime_two (by omega),
      pow_succ _ (t+1), ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ (by decide : 0 < 2),
      ih, pow_succ]
    push_cast
    ring

private theorem depthWeight_window (r d : ℕ) (hl : r < d) (hu : d ≤ 2*r) :
    depthWeight r d = -removalWeight d := by
  obtain ⟨_, _, h⟩ := depthWeight_bound
  have hz := (h d (by omega)).2.1 d (by omega) le_rfl
  have hs : dilatedSign d d = 1 := by
    simp [dilatedSign, Nat.div_self (show 0 < d by omega)]
  unfold depthWeight at hz ⊢
  rw [← sum_Ioc_consecutive _ (Nat.zero_le r) hl.le,
    sum_eq_single_of_mem d (mem_Ioc.mpr ⟨hl, le_rfl⟩ : d ∈ Ioc r d) (by
      intro i hi hne
      obtain ⟨hi₁, hi₂⟩ := mem_Ioc.mp hi
      have hn : ¬i ∣ d := by
        rintro ⟨t,ht⟩
        have h2 : 2 ≤ t := by
          by_contra! ht'
          rcases show t = 0 ∨ t = 1 by omega with h0 | h1
          · simp [h0] at ht; omega
          · simp [h1] at ht; omega
        have := Nat.mul_le_mul_left i h2
        omega
      rw [dilatedSign, ite_eq_right hn, mul_zero]), hs, mul_one] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- The first surviving coefficient has magnitude at least one, and
its index is at most twice the removal depth. -/
theorem depthWeight_first (r : ℕ) (hr : 1 ≤ r) :
    ∃ d : ℕ, r < d ∧ d ≤ 2*r ∧ 1 ≤ |depthWeight r d| ∧
      ∀ i : ℕ, r < i → i < d → depthWeight r i = 0 := by
  classical
  have hex : ∃ d : ℕ, r < d ∧ d ≤ 2*r ∧ depthWeight r d ≠ 0 := by
    have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
    have hu : 2^(Nat.log 2 r+1) ≤ 2*r := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    refine ⟨_, hl, hu, ?_⟩
    rw [depthWeight_window r _ hl hu, removalWeight_two_pow]
    exact neg_ne_zero.mpr (by positivity)
  obtain ⟨hl,hu,hn⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hl, hu, ?_, ?_⟩
  · obtain ⟨z,hz⟩ := removalWeight_int (Nat.find hex) (by omega)
    rw [depthWeight_window r _ hl hu, hz, neg_ne_zero] at hn
    rw [depthWeight_window r _ hl hu, hz, abs_neg]
    exact_mod_cast Int.one_le_abs (show z ≠ 0 by exact_mod_cast hn)
  · intro i hi hi'
    by_contra h
    exact Nat.find_min hex hi' ⟨hi, hi'.le.trans hu, h⟩

end PrimeGeometry.Layers
