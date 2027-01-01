module

public import Mathlib.NumberTheory.Chebyshev

/-! # Higher prime powers at the two staircase scales -/

@[expose] public section

namespace PrimeGeometry.Layers

/-- The total log weight from prime powers of exponent at least two
at cutoffs `k` and `2*k`. -/
noncomputable def powerGap (k : ℕ) : ℝ :=
  (Chebyshev.psi k - Chebyshev.theta k) +
  (Chebyshev.psi ↑(2*k : ℕ) - Chebyshev.theta ↑(2*k : ℕ))

private theorem gap_mono :
    Monotone (fun x : ℝ => Chebyshev.psi x - Chebyshev.theta x) := by
  intro x y hxy
  simp only [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy))
  · simp

/-- Increasing the cutoffs only adds nonnegative von Mangoldt weights. -/
theorem powerGap_mono : Monotone powerGap := by
  intro j k hjk
  exact add_le_add (gap_mono (Nat.cast_le.mpr hjk))
    (gap_mono (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hjk)))

theorem powerGap_nonneg (k : ℕ) : 0 ≤ powerGap k :=
  add_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _))
    (sub_nonneg.mpr (Chebyshev.theta_le_psi _))

/-- A common square-root bound at every scale satisfying `R*k ≤ m²`. -/
theorem powerGap_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ (m R k : ℕ), R*k ≤ m^2 →
    Real.sqrt R * powerGap k ≤ A * m := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hc : 0 ≤ C := by simpa [Chebyshev.psi_one, Chebyshev.theta_one] using hC 1
  refine ⟨C * (1 + Real.sqrt 2), by positivity, ?_⟩
  intro m R k h
  have hs : Real.sqrt R * Real.sqrt k ≤ (m : ℝ) := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast h⟩
  have hd : powerGap k ≤ C * (1 + Real.sqrt 2) * Real.sqrt k := by
    refine (add_le_add (hC k) (hC ↑(2*k : ℕ))).trans ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2)]
    exact le_of_eq (by ring)
  calc
    _ ≤ Real.sqrt R * (C * (1 + Real.sqrt 2) * Real.sqrt k) :=
      mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)
    _ = C * (1 + Real.sqrt 2) * (Real.sqrt R * Real.sqrt k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

end PrimeGeometry.Layers
