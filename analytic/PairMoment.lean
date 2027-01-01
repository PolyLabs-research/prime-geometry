module

public import PairTail
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A sufficient condition using the sizes of the retained pairs

Cauchy–Schwarz with the weights r and 1/r costs just one harmonic sum.
Only the cancellation inside each pair is needed for this approach.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset

noncomputable def pairMass (m : ℕ) : ℝ :=
  ∑ r ∈ Ioc 0 (m/4), |bandPair (m^2) r|

noncomputable def pairMoment (m : ℕ) : ℝ :=
  ∑ r ∈ Ioc 0 (m/4), r * bandPair (m^2) r ^ 2

theorem pairMass_sq_le (m : ℕ) :
    pairMass m ^ 2 ≤ (1 + log (m : ℝ)) * pairMoment m := by
  let s := Ioc 0 (m/4)
  let f (r : ℕ) := (√(r : ℝ))⁻¹
  let g (r : ℕ) := √(r : ℝ) * |bandPair (m^2) r|
  have he : pairMass m = ∑ r ∈ s, f r * g r := by
    apply sum_congr rfl
    intro r hr
    have := (mem_Ioc.mp hr).1
    unfold f g
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hf : ∑ r ∈ s, f r ^ 2 ≤ 1 + log (m : ℝ) := by
    have hd : s ⊆ Icc 1 m := by
      intro r hr
      have := mem_Ioc.mp hr
      exact mem_Icc.mpr (by omega)
    calc
      _ = ∑ r ∈ s, (r : ℝ)⁻¹ := by
        simp only [f, inv_pow, sq_sqrt (Nat.cast_nonneg _)]
      _ ≤ ∑ r ∈ Icc 1 m, (r : ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hd (by intros; positivity)
      _ = (harmonic m : ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; rfl
      _ ≤ _ := harmonic_le_one_add_log m
  have hg : ∑ r ∈ s, g r ^ 2 = pairMoment m := by
    simp only [g, mul_pow, sq_sqrt (Nat.cast_nonneg _), sq_abs]
    rfl
  rw [he, ← hg]
  exact (sum_mul_sq_le_sq_mul_sq s f g).trans (mul_le_mul_of_nonneg_right hf (by positivity))

/-- An absolute bound suffices, even if the pairs have the same sign. -/
theorem RH_of_pairMass {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m : ℕ, 2 ≤ m → pairMass m ≤ C * (m * log (m : ℝ)^2)) :
    RiemannHypothesis :=
  shortPairs_iff_RH.mp ⟨C, hC, fun m hm => (abs_sum_le_sum_abs _ _).trans (h m hm)⟩

/-- A weighted second moment estimate would suffice for RH. The
hypothesis is a research target, separate from the proved implication. -/
theorem RH_of_pairMoment {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m : ℕ, 2 ≤ m → pairMoment m ≤ C * ((m : ℝ)^2 * log (m : ℝ)^3)) :
    RiemannHypothesis := by
  apply RH_of_pairMass (C := √(3*C)) (by positivity)
  intro m hm
  have h₁ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : 1/2 ≤ log (m : ℝ) := by linarith [log_two_gt_d9, log_le_log (by norm_num) h₁]
  have hp : 0 ≤ pairMoment m := by unfold pairMoment; positivity
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := pairMass_sq_le m
    _ ≤ (3 * log (m : ℝ)) * (C * ((m : ℝ)^2 * log (m : ℝ)^3)) :=
      mul_le_mul (by linarith) (h m hm) hp (by linarith)
    _ = _ := by rw [mul_pow, sq_sqrt (by positivity)]; ring

end PrimeGeometry.Layers
