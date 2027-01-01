module

public import FrontBand

/-!
# Parity of the first cubic depth

Writing x = 25l² - 15l, the depth is ⌈x/3⌉. The integer x is
even and its remainder modulo three is zero or one. Thus that
ceiling is always even and the next coefficient has magnitude at
most one, including the case where it vanishes.
-/

public section

namespace PrimeGeometry.Layers

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The cubic depth is the ceiling of a quadratic divided by three. -/
theorem cubic_depth_formula (l : ℕ) (hl : 1 ≤ l) :
    (5*l-1)^3 / (15*l) = (25*l^2 - 15*l + 2) / 3 := by
  let x := 25*l^2 - 15*l
  have hx : x + 15*l = 25*l^2 := Nat.sub_add_cancel (by nlinarith)
  have he : (5*l - 1)^3 + 1 = 5*l * (x+3) := by
    zify [show 1 ≤ 5*l by omega] at hx ⊢
    linear_combination -5*(l:ℤ)*hx
  let r := (x+2)/3
  have hu : 3*r ≤ x+2 := by omega
  have hd : x ≤ 3*r := by omega
  apply Nat.div_eq_of_lt_le
  · change r * (15*l) ≤ _
    nlinarith only [he, hl, Nat.mul_le_mul_left (5*l) hu]
  · change _ < (r+1)*(15*l)
    nlinarith only [he, Nat.mul_le_mul_left (5*l) hd]

/-- The two possible residues of the numerator force an even depth. -/
theorem cubic_depth_even (l : ℕ) (hl : 1 ≤ l) : Even ((5*l-1)^3 / (15*l)) := by
  rw [cubic_depth_formula l hl, Nat.even_iff]
  let x := 25*l^2 - 15*l
  have hx : x + 15*l = 25*l^2 := Nat.sub_add_cancel (by nlinarith)
  have h2 : x % 2 = 0 := by
    have he := congrArg (fun n => n % 2) hx
    change (x + 15*l) % 2 = 25*l^2 % 2 at he
    rw [Nat.add_mod, Nat.mul_mod 15, Nat.mul_mod 25, Nat.pow_mod] at he
    have h : l % 2 = 0 ∨ l % 2 = 1 := by omega
    rcases h with h | h <;> rw [h] at he <;> norm_num at he <;> omega
  have h3 : x % 3 ≤ 1 := by
    have he := congrArg (fun n => n % 3) hx
    change (x + 15*l) % 3 = 25*l^2 % 3 at he
    rw [Nat.add_mod, Nat.mul_mod 15, Nat.mul_mod 25, Nat.pow_mod] at he
    have h : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
    rcases h with h | h | h <;> rw [h] at he <;> norm_num at he <;> omega
  change (x+2)/3 % 2 = 0
  omega

/-- At the first index past an exact cubic cutoff, the removal weight
has no correction from an even index. -/
theorem front_first_unit (m : ℕ) (hc : shiftLimit m = (overlapCut m)^3) :
    |depthWeight (shiftDepth m (15 * overlapLevel m))
      (shiftDepth m (15 * overlapLevel m) + 1)| ≤ 1 := by
  let r := shiftDepth m (15 * overlapLevel m)
  have hl : 1 ≤ overlapLevel m := Nat.succ_pos _
  have he : Even r := by
    unfold r shiftDepth
    rw [hc]
    exact cubic_depth_even _ hl
  have hr : 1 ≤ r := by
    unfold r shiftDepth
    rw [hc, overlapCut, cubic_depth_formula _ hl]
    have hs : overlapLevel m ≤ (overlapLevel m)^2 := Nat.le_self_pow (by decide) _
    omega
  have ho : ¬ 2 ∣ r+1 := by rw [Nat.even_iff] at he; omega
  change |depthWeight r (r+1)| ≤ 1
  rw [depthWeight_window r (r+1) (by omega) (by omega), abs_neg,
      removalWeight_moebius _ (by omega), ite_eq_right ho, mul_zero, add_zero]
  exact_mod_cast (abs_moebius_le_one (n := r+1))

end PrimeGeometry.Layers
