module

public import ClassPower

/-!
# An isolated width at levels three times a power of two

At level 3s, the band endpoint 64s and row 64s² produce a power of two
in the upper half of the width range. The coefficient survives for
every choice of the two new endpoints.
-/

public section

namespace PrimeGeometry.Layers

/-- At depth ⌊K³/a⌋ the chosen power of two exceeds half the largest
width and reaches at least as far as the new endpoint. -/
theorem class_power_family (m n s d e r : ℕ)
    (hs : s = 2^n) (hs' : 2 ≤ s) (hL : overlapLevel m = 3*s)
    (hr : r = overlapCut m ^ 3 / (15*overlapLevel m)) (he : e ≤ r + 3*s) :
    let a := 15*overlapLevel m
    let u := 4096*s^3
    u = 2^(12+3*n) ∧ a*e ≤ u ∧ u ≤ 2*a*r ∧ 2*a*r < 2*u ∧
      mergedWidth m a r d e u = 768*(s:ℝ)^3 := by
  intro a u
  have ha : a = 45*s := by unfold a; omega
  have hlow : 29*s ≤ 2*overlapCut m := by unfold overlapCut; omega
  have hhigh : overlapCut m ≤ 15*s := by unfold overlapCut; omega
  have hi : 64*s^2 ≤ r := by
    rw [hr, Nat.le_div_iff_mul_le (by omega : 0 < 15*overlapLevel m), hL]
    nlinarith only [Nat.pow_le_pow_left hlow 3]
  have har : a*r ≤ (15*s)^3 := by
    rw [hr]
    exact (Nat.mul_div_le _ _).trans (Nat.pow_le_pow_left hhigh 3)
  have hpow : u = 2^(12+3*n) := by
    unfold u
    rw [hs, pow_add, mul_comm 3 n, pow_mul]
    norm_num
  refine ⟨hpow, ?_, ?_, ?_, ?_⟩
  · refine (Nat.mul_le_mul_left a he).trans ?_
    unfold u
    rw [mul_add, ha]
    rw [ha] at har
    nlinarith only [har, Nat.pow_le_pow_right (by omega : 0 < s) (by decide : 2 ≤ 3)]
  · unfold u
    rw [ha]
    nlinarith only [Nat.mul_le_mul_left s hi]
  · unfold u
    nlinarith only [har, show 0 < s^3 by positivity]
  · have hu : 64*s*(64*s^2) = u := by unfold u; ring
    have hi' : 2 ≤ 64*s^2 := by
      have : 0 < s^2 := by positivity
      omega
    rw [← hu, mergedWidth_power_band m r d e _ _ _ (by omega) (by omega)
      hi' hi (hu.trans hpow)]
    push_cast
    ring

end PrimeGeometry.Layers
