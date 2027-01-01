module

public import Mathlib.NumberTheory.Chebyshev

/-!
# Width of a paired band below a square

Before rounding, the width is 2m²/(16r²−1). The integer width can
exceed it by at most one. For 4r ≤ m this costs at most m²/(16r²).
-/

public section

namespace PrimeGeometry.Layers

/-- All three endpoints lie in the positive range and are ordered. -/
theorem band_endpoints {m r : ℕ} (hr : 1 ≤ r) (hm : 4*r ≤ m) :
    1 ≤ m^2/(4*r+1) ∧ m^2/(4*r+1) ≤ m^2/(4*r) ∧
    m^2/(4*r) ≤ m^2/(4*r-1) ∧ m^2/(4*r-1) ≤ m^2 := by
  refine ⟨Nat.div_pos ?_ (by omega), Nat.div_le_div_left (by omega) (by omega),
    Nat.div_le_div_left (by omega) (by omega), Nat.div_le_self _ _⟩
  have h : 2 ≤ m := by omega
  nlinarith

private lemma quotient_rounding (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) / d ≤ (↑(n/d) : ℝ) + 1 := by
  rw [div_le_iff₀ (by positivity : 0 < (d:ℝ)), add_mul, one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a := n) hd).le

private lemma real_width (x y : ℝ) (hy : 1 ≤ y) :
    (x^2 / (4*y-1) - x^2 / (4*y+1)) * y^2 ≤ 2*x^2/15 := by
  have h₁ : 0 < 4*y-1 := by linarith
  have h₂ : 0 < 4*y+1 := by linarith
  have hs : x^2 ≤ x^2 * y^2 := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hy)
  field_simp
  linarith

/-- The combined width times the square of the band index is at most m²/5. -/
theorem band_width {m r : ℕ} (hr : 1 ≤ r) (hm : 4*r ≤ m) :
    ((↑(m^2/(4*r-1) : ℕ) : ℝ) - (↑(m^2/(4*r+1) : ℕ) : ℝ)) * (r:ℝ)^2 ≤ (m:ℝ)^2/5 := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hm' : 4*(r:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hs : (4*(r:ℝ))^2 ≤ (m:ℝ)^2 := pow_le_pow_left₀ (by positivity) hm' 2
  have hi := Nat.cast_div_le (α := ℝ) (m := m^2) (n := 4*r-1)
  have lo := quotient_rounding (m^2) (4*r+1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ 4*r)] at hi
  push_cast at hi lo
  calc
    _ ≤ ((m:ℝ)^2 / (4*r-1) - (m:ℝ)^2 / (4*r+1) + 1) * (r:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ _ := by
      rw [add_mul, one_mul]
      linarith [real_width m r hr', sq_nonneg (m:ℝ)]

end PrimeGeometry.Layers
