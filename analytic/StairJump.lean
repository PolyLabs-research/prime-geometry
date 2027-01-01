module

public import StairBalanced

/-!
# A single new row of square differences

Write a new difference as `a * b` with `a + b = 2*k`. If both sides are
at least four, each fits in the previous staircase paired with two or
three. Their LCM therefore divides the previous period, and their GCD
divides the sum of the sides. The two short sides are handled separately.
-/

public section

namespace PrimeGeometry.Layers

/-- Pair a side with the shortest admissible side of its parity. -/
private theorem side_dvd_previous {a k : ℕ} (ha : 4 ≤ a) (hu : a+4 ≤ 2*k) :
    a ∣ stairPeriod (k-1) := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · exact (dvd_mul_left a 2).trans
      (sides_dvd_stairPeriod (by decide : 2 ≤ 2) (by omega) (by omega) (by omega))
  · exact (dvd_mul_left a 3).trans
      (sides_dvd_stairPeriod (by decide : 2 ≤ 3) (by omega) (by omega) (by omega))

private theorem interior_dvd {a b k : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) (hs : a+b = 2*k) :
    a*b ∣ stairPeriod (k-1) * (2*k) := by
  have hd : a.gcd b ∣ 2*k := hs ▸ Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  rw [← Nat.lcm_mul_gcd]
  exact Nat.mul_dvd_mul (Nat.lcm_dvd (side_dvd_previous ha (by omega))
    (side_dvd_previous hb (by omega))) hd

/-- The side of length two gives `4*(k-1)`. The previous square
`(k-1)^2` suffices after multiplication by `2*k`, since `k*(k-1)` is even. -/
private theorem side_two_dvd {k : ℕ} (hk : 3 ≤ k) :
    2*(2*k-2) ∣ stairPeriod (k-1) * (2*k) := by
  have h₄ : 4 ∣ 2*(k*(k-1)) := Nat.mul_dvd_mul_left 2 (Nat.even_mul_pred_self k).two_dvd
  calc
    _ = (k-1)*4 := by omega
    _ ∣ (k-1)*(2*(k*(k-1))) := Nat.mul_dvd_mul_left _ h₄
    _ = (k-1)^2*(2*k) := by ring
    _ ∣ _ := Nat.mul_dvd_mul_right (sq_dvd_stairPeriod (by omega) le_rfl) _

/-- All growth between consecutive staircase heights divides the product
of the side sum and the side opposite three. -/
theorem stair_jump_dvd {k : ℕ} (hk : 2 ≤ k) :
    stairPeriod k ∣ stairPeriod (k-1) * ((2*k)*(2*k-3)) := by
  by_cases hsmall : k < 4
  · interval_cases k <;> decide +kernel
  apply stairPeriod_dvd_iff.mpr
  intro i hi j hj
  by_cases h : i < k
  · exact dvd_mul_of_dvd_left
      (stairPeriod_dvd_iff.mp (dvd_refl (stairPeriod (k-1))) i (by omega) j hj) _
  have he : i = k := by omega
  subst i
  rw [Nat.sq_sub_sq, mul_comm (k+j)]
  rcases (show k-j = 2 ∨ k-j = 3 ∨ 4 ≤ k-j by omega) with h₂ | h₃ | h₄
  · rw [h₂, show k+j = 2*k-2 by omega, ← mul_assoc]
    exact dvd_mul_of_dvd_left (side_two_dvd (by omega)) _
  · rw [h₃, show k+j = 2*k-3 by omega]
    have hd : 3 ∣ stairPeriod (k-1) :=
      (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans (sq_dvd_stairPeriod (by decide) (by omega))
    exact Nat.mul_dvd_mul hd (dvd_mul_left _ _)
  · rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (interior_dvd h₄ (by omega) (by omega)) _

/-- A one-step increase of the staircase logarithm costs at most `2 log(2k)`. -/
theorem stair_jump_log {k : ℕ} (hk : 2 ≤ k) :
    Real.log (stairPeriod k) - Real.log (stairPeriod (k-1)) ≤ 2 * Real.log (2*(k:ℝ)) := by
  have hprev := Nat.pos_of_ne_zero (stairPeriod_ne_zero (k-1))
  have hu : stairPeriod k ≤ stairPeriod (k-1) * (2*k)^2 := by
    have hpos : 0 < 2*k-3 := by omega
    have hd := Nat.le_of_dvd (by positivity) (stair_jump_dvd hk)
    rw [sq]
    exact hd.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have hl : (stairPeriod k : ℝ) ≤ stairPeriod (k-1) * (2*(k:ℝ))^2 := by exact_mod_cast hu
  have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (stairPeriod_ne_zero k))) hl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h
  linarith

end PrimeGeometry.Layers
