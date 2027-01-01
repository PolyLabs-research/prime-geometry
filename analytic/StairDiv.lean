module

public import Staircase
public import Mathlib.NumberTheory.Chebyshev

/-!
# Divisors of the staircase LCM

Each difference of squares has sides `i - j` and `i + j` of the same parity.
Reversing this construction lets us place prescribed powers into the LCM.
-/

public section

namespace PrimeGeometry.Layers

private theorem fold_lcm_dvd_iff (l : List ℕ) (a m : ℕ) :
    l.foldl Nat.lcm a ∣ m ↔ a ∣ m ∧ ∀ x ∈ l, x ∣ m := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.lcm_dvd_iff, and_assoc]

/-- A multiple of the staircase period is exactly a common multiple of all
nonadjacent differences in the list of squares. -/
theorem stairPeriod_dvd_iff {k m : ℕ} :
    stairPeriod k ∣ m ↔ ∀ i ≤ k, ∀ j, j + 2 ≤ i → i ^ 2 - j ^ 2 ∣ m := by
  rw [stairPeriod, fold_lcm_dvd_iff]
  simp only [one_dvd, true_and, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · intro h i hi j hj
    exact h _ ⟨i, by omega, j, by omega, rfl⟩
  · rintro h _ ⟨i, hi, j, hj, rfl⟩
    exact h i (by omega) j (by omega)

private theorem dvd_lcmUpto {a n : ℕ} (ha : 1 ≤ a) (hn : a ≤ n) : a ∣ Nat.lcmUpto n :=
  Finset.dvd_lcm (f := id) (b := a) (Finset.mem_Icc.mpr ⟨ha, hn⟩)

/-- The two sides have lengths at most `k` and `2*k - 2`, respectively. -/
theorem stairPeriod_dvd_of_add_le {k m : ℕ} (hm : 2 * k - 2 ≤ m) :
    stairPeriod k ∣ Nat.lcmUpto k * Nat.lcmUpto m := by
  apply stairPeriod_dvd_iff.mpr
  intro i hi j hj
  rw [Nat.sq_sub_sq, mul_comm (i+j)]
  exact mul_dvd_mul (dvd_lcmUpto (by omega) (by omega)) (dvd_lcmUpto (by omega) (by omega))

theorem stairPeriod_dvd (k : ℕ) :
    stairPeriod k ∣ Nat.lcmUpto k * Nat.lcmUpto (2*k) :=
  stairPeriod_dvd_of_add_le (by omega)

theorem stairPeriod_ne_zero (k : ℕ) : stairPeriod k ≠ 0 :=
  ne_zero_of_dvd_ne_zero (mul_ne_zero (Nat.lcmUpto_ne_zero k) (Nat.lcmUpto_ne_zero (2*k)))
    (stairPeriod_dvd k)

/-- The half-sum and half-difference of eligible sides give a pair of indices. -/
theorem sides_dvd_stairPeriod {a b k : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hpar : a % 2 = b % 2) (hsum : a + b ≤ 2*k) : a * b ∣ stairPeriod k := by
  let i := (b+a)/2
  let j := (b-a)/2
  have hi : i ≤ k := by unfold i; omega
  have hsub : i - j = a := by unfold i j; omega
  have hadd : i + j = b := by unfold i j; omega
  have h := stairPeriod_dvd_iff.mp (dvd_refl (stairPeriod k)) i hi j (by omega)
  rwa [Nat.sq_sub_sq, hsub, hadd, mul_comm] at h

/-- Every square of side at least two through height `k` occurs. -/
theorem sq_dvd_stairPeriod {a k : ℕ} (ha : 2 ≤ a) (hk : a ≤ k) :
    a^2 ∣ stairPeriod k := by
  rw [sq]
  exact sides_dvd_stairPeriod ha le_rfl rfl (by omega)

/-- Take the sides `a` and `p*a`. At the even prime both are even by `p ∣ a`. -/
theorem pair_dvd_stairPeriod {p a k : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hd : p ∣ a) (hk : (p+1)*a ≤ 2*k) : a*(p*a) ∣ stairPeriod k := by
  rw [add_mul, one_mul] at hk
  refine sides_dvd_stairPeriod ha (Nat.le_mul_of_pos_left a hp.pos) ?_ (by omega)
  rcases hp.eq_two_or_odd with rfl | ho
  · obtain ⟨m, hm⟩ := hd
    omega
  · rw [Nat.mul_mod, ho, one_mul, Nat.mod_mod]

private theorem prime_le_of_dvd_lcmUpto {p n : ℕ} (hp : p.Prime) (h : p ∣ Nat.lcmUpto n) :
    p ≤ n := by
  have hm := hp.mem_primeFactors h (Nat.lcmUpto_ne_zero n)
  rw [Nat.primeFactors_lcmUpto] at hm
  exact (Nat.mem_primesLE.mp hm).1

/-- Every prime through `2*k - 3` occurs, and no larger prime can occur. -/
theorem prime_dvd_stairPeriod {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) :
    p ∣ stairPeriod k ↔ p ≤ 2*k-3 := by
  constructor
  · intro hd
    rcases hp.dvd_mul.mp (hd.trans (stairPeriod_dvd_of_add_le le_rfl)) with h | h
    · have := prime_le_of_dvd_lcmUpto hp h
      omega
    · have := prime_le_of_dvd_lcmUpto hp h
      have := hp.eq_two_or_odd
      omega
  · intro h
    by_cases hl : p ≤ k
    · exact (dvd_pow_self p (by decide : 2 ≠ 0)).trans (sq_dvd_stairPeriod hp.two_le hl)
    have := hp.eq_two_or_odd
    exact (dvd_mul_left p 3).trans
      (sides_dvd_stairPeriod (by decide : 2 ≤ 3) (by omega) (by omega) (by omega))

theorem primeFactors_stairPeriod {k : ℕ} (hk : 3 ≤ k) :
    (stairPeriod k).primeFactors = Nat.primesLE (2*k-3) := by
  ext p
  rw [Nat.mem_primeFactors, Nat.mem_primesLE]
  exact ⟨fun ⟨hp, hd, _⟩ => ⟨(prime_dvd_stairPeriod hp hk).mp hd, hp⟩,
    fun ⟨hl, hp⟩ => ⟨hp, (prime_dvd_stairPeriod hp hk).mpr hl, stairPeriod_ne_zero k⟩⟩

/-- Counting the distinct primes in the period recovers the prime counting function. -/
theorem primeCounting_stairPeriod {k : ℕ} (hk : 3 ≤ k) :
    (stairPeriod k).primeFactors.card = Nat.primeCounting (2*k-3) := by
  rw [primeFactors_stairPeriod hk, Nat.primesLE_card_eq_primeCounting]

/-- Counting the same primes with logarithmic weights recovers Chebyshev's theta function. -/
theorem theta_stairPeriod {k : ℕ} (hk : 3 ≤ k) :
    (∑ p ∈ (stairPeriod k).primeFactors, Real.log p) = Chebyshev.theta (↑(2*k-3) : ℝ) := by
  rw [primeFactors_stairPeriod hk, Chebyshev.theta_eq_sum_primesLE_log]

end PrimeGeometry.Layers
