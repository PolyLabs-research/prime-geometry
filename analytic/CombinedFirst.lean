module

public import CombinedWeight

/-!
# The first coefficient at a power-of-two overlap level

At quotient 15L, only the first surviving denominator 5L contributes.
The missing cancellation at this denominator recovers exactly its
removal weight. At L = 2^(t+1), the weight is −2^t.
-/

public section

namespace PrimeGeometry.Layers

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The first band reads the coefficient that the very next step of
denominator removal would have used. -/
theorem first_band_weight (m : ℕ) :
    bandWeight m (15 * overlapLevel m) = removalWeight (5 * overlapLevel m) := by
  have hL : 0 < overlapLevel m := Nat.succ_pos _
  have hK : 1 ≤ overlapCut m := by unfold overlapCut; omega
  have hd : 2 ≤ 5 * overlapLevel m := by omega
  have he : overlapCut m + 1 = 5 * overlapLevel m := by unfold overlapCut; omega
  obtain ⟨_, _, h⟩ := depthWeight_bound
  have hz := (h _ (show 1 ≤ 5 * overlapLevel m by omega)).2.1 _ hd le_rfl
  have hi : depthWeight (overlapCut m) (5 * overlapLevel m) +
      removalWeight (5 * overlapLevel m) = 0 := by
    unfold depthWeight at hz ⊢
    rw [← he, sum_Ioc_succ_top (Nat.zero_le _), he] at hz
    have hs : dilatedSign (5 * overlapLevel m) (5 * overlapLevel m) = 1 := by
      simp [dilatedSign, Nat.div_self (show 0 < 5 * overlapLevel m by omega)]
    rwa [hs, mul_one] at hz
  rw [bandWeight, rowWeight, sum_eq_single_of_mem (5 * overlapLevel m) (mem_Ioc.mpr
    ⟨by omega, by omega⟩), ite_eq_right (show ¬4 * (5 * overlapLevel m) ≤ 15 * overlapLevel m by omega)]
  · linarith only [hi]
  · intro d hd' hne
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hd'
    rw [(h _ hK).2.1 d (by omega) (by omega), zero_mul]

private theorem removalWeight_five_pow (t : ℕ) :
    removalWeight (5 * 2^(t+1)) = -(2:ℝ)^t := by
  have hc : Nat.Coprime 5 2 := by decide
  have h5 : removalWeight 5 = -1 := by
    rw [removalWeight_moebius 5 (by decide), moebius_apply_prime Nat.prime_five]
    norm_num
  induction t with
  | zero =>
    rw [removalWeight_moebius _ (by decide), isMultiplicative_moebius.2 (hc.pow_right _),
      moebius_apply_prime Nat.prime_five, pow_one, moebius_apply_prime Nat.prime_two]
    norm_num [h5]
  | succ t ih =>
    rw [removalWeight_moebius _ (by positivity), isMultiplicative_moebius.2 (hc.pow_right _),
      moebius_apply_prime_pow Nat.prime_two (by omega), ite_eq_right (by omega), mul_zero,
      Int.cast_zero, zero_add, pow_succ _ (t+1), ← mul_assoc, ite_eq_left (dvd_mul_left _ _),
      Nat.mul_div_cancel _ (by decide : 0 < 2), ih, pow_succ]
    ring

/-- On the dyadic levels the first band's absolute weight is half the
level, so these first bands are never absent from the sum. -/
theorem first_dyadic_weight (m t : ℕ) (h : overlapLevel m = 2^(t+1)) :
    bandWeight m (15 * overlapLevel m) = -(2:ℝ)^t := by
  rw [first_band_weight, h, removalWeight_five_pow]

end PrimeGeometry.Layers
