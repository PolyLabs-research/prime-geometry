module

public import FrontBand

/-!
# The odd part of the first weight

The removal weight at an index is a power of two times the Möbius
value of its odd part. When the level is a multiple of five, the
first band samples an index divisible by 25 and so has zero weight.
-/

public section

namespace PrimeGeometry.Layers

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The first doubling leaves the removal weight unchanged. Each
subsequent doubling multiplies it by two. -/
theorem removalWeight_odd_part (u v : ℕ) (hu : Odd u) :
    removalWeight (2^v * u) = (2:ℝ)^(v-1) * (μ u : ℝ) := by
  have hc := hu.coprime_two_left
  have hp := hu.pos
  induction v with
  | zero =>
    rw [pow_zero, one_mul, removalWeight_moebius u hp,
      ite_eq_right (Nat.prime_two.coprime_iff_not_dvd.mp hc)]
    simp
  | succ v ih =>
    rw [removalWeight_moebius _ (by positivity), isMultiplicative_moebius.2 (hc.pow_left _),
      moebius_apply_prime_pow Nat.prime_two (by omega), pow_succ' (2:ℕ), mul_assoc,
      ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by decide : 0 < 2), ih]
    cases v with
    | zero => norm_num; ring
    | succ v =>
      rw [ite_eq_right (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

/-- A pointwise bound in terms of the index alone. -/
theorem removalWeight_le_self (n : ℕ) (hn : 1 ≤ n) :
    |removalWeight n| ≤ (n:ℝ) := by
  obtain ⟨v, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  rw [removalWeight_odd_part u v hu, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^(v-1))]
  calc
    _ ≤ (2:ℝ)^(v-1) := mul_le_of_le_one_right (by positivity)
      (by exact_mod_cast (abs_moebius_le_one (n := u)))
    _ ≤ (2:ℝ)^v := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    _ ≤ _ := by exact_mod_cast Nat.le_mul_of_pos_right (2^v) hu.pos

/-- At levels divisible by five the first band has weight zero. -/
theorem first_band_vanishes (m : ℕ) (h : 5 ∣ overlapLevel m) :
    bandWeight m (15 * overlapLevel m) = 0 := by
  have hl : 0 < overlapLevel m := Nat.succ_pos _
  obtain ⟨k, hk⟩ := h
  obtain ⟨v, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  have hodd : Odd (5*5*u) := (show Odd (5*5 : ℕ) from ⟨12, rfl⟩).mul hu
  have hs : ¬Squarefree (5*5*u) := fun hsf =>
    Nat.squarefree_iff_prime_squarefree.mp hsf 5 Nat.prime_five (dvd_mul_right _ _)
  rw [first_band_weight, hk, show 5 * (5 * (2^v * u)) = 2^v * (5*5*u) by ring,
    removalWeight_odd_part _ _ hodd, moebius_eq_zero_of_not_squarefree hs, Int.cast_zero,
    mul_zero]

/-- If the first surviving copy stays in the first band until the
second copy enters, the entire front interval then contributes zero. -/
theorem front_vanishes (m d e : ℕ) (h : 5 ∣ overlapLevel m)
    (hp : FrontPair (shiftDepth m (15 * overlapLevel m)) d e)
    (hg : 15 * overlapLevel m * e ≤ (15 * overlapLevel m + 1) * d) :
    frontReading m (15 * overlapLevel m) (shiftDepth m (15 * overlapLevel m)) d e = 0 := by
  have hl : 0 < overlapLevel m := Nat.succ_pos _
  rw [front_endpoints m _ _ d e (by omega) hp hg, first_band_vanishes m h,
    mul_zero, neg_zero, zero_mul]

end PrimeGeometry.Layers
