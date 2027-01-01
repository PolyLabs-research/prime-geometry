module

public import ShiftMass
public import ShiftWidth
public import ShiftIdentity

/-!
# Alternation at the scale of a whole group

Write H(k) for the sum of |a_d|/d up to k. Alternating a frozen group
at height m²/d costs at most a constant times m sqrt(a/d) H(K).
The bound comes from the shared endpoints of the clipped intervals.
-/

public section

namespace PrimeGeometry.Layers

open Real Finset

theorem alt_theta_root :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |alt n thetaError| ≤ C * √(n:ℝ) := by
  obtain ⟨C,hC,h⟩ := alt_theta_error
  refine ⟨2*C, by positivity, fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn, alt]
  have hl : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast show 1 ≤ n by omega)
  linarith only [h n, mul_le_mul_of_nonneg_left hl hC]

private theorem root_endpoint (m a d q : ℕ) (hd : 1 ≤ d) (ha : 1 ≤ a) (hq : a ≤ q) :
    √(↑(m^2/d/q) : ℝ) ≤ (m:ℝ) / (√(a:ℝ) * √(d:ℝ)) := by
  have h : (a*d) * (m^2/d/q) ≤ m^2 := by
    calc
      _ ≤ (q*d) * (m^2/d/q) := by gcongr
      _ = d * (q * (m^2/d/q)) := by ring
      _ ≤ d * (m^2/d) := Nat.mul_le_mul_left d (Nat.mul_div_le _ _)
      _ ≤ _ := Nat.mul_div_le _ _
  rw [le_div_iff₀ (by positivity), ← sqrt_mul (Nat.cast_nonneg a),
    ← sqrt_mul (by positivity), sqrt_le_iff]
  exact ⟨by positivity, by rw [mul_comm]; exact_mod_cast h⟩

theorem alt_frozenBand_bound {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n : ℕ, |alt n thetaError| ≤ C * √(n:ℝ))
    (m a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    |alt (m^2/d) (frozenBand m a thetaError)| ≤
      (12 * C * m * √(a:ℝ) * removalHarm (overlapCut m)) / √(d:ℝ) := by
  rw [alt_frozenBand]
  let B := C * ((m:ℝ) / (√(a:ℝ) * √(d:ℝ)))
  have hB : 0 ≤ B := by unfold B; positivity
  refine (frozenBand_bound_six _ _ _ _ hB fun q hq =>
    (h _).trans (mul_le_mul_of_nonneg_left (root_endpoint m a d q hd ha hq) hc)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (depthWeight_mass (overlapCut m) (2*a)) (by norm_num : (0:ℝ) ≤ 6)) hB).trans_eq ?_
  unfold B
  push_cast
  field_simp
  rw [sq_sqrt (by positivity)]
  ring

/-- Explicit error estimate for an arbitrary positive shift depth r. -/
theorem shiftedBand_bound {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n : ℕ, |alt n thetaError| ≤ C * √(n:ℝ))
    (m a r : ℕ) (hm : 1 ≤ m) (ha : 1 ≤ a) (hr : 1 ≤ r) :
    |bandTotal m a (2*a) thetaError - shiftedBand m a r thetaError| ≤
      12 * C * m * √((a:ℝ) * r) * removalHarm (overlapCut m) * removalHarm r := by
  rw [frozenBand_shift_identity _ _ _ hm hr]
  let D := 12 * C * m * √(a:ℝ) * removalHarm (overlapCut m)
  have hD : 0 ≤ D := by
    have := removalHarm_nonneg (overlapCut m)
    unfold D
    positivity
  calc
    _ ≤ D * ∑ d ∈ Ioc 0 r, |removalWeight d| / √(d:ℝ) := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro d hd
      rw [abs_mul, ← mul_div_assoc, mul_comm D, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (alt_frozenBand_bound hc h m a d ha
        (mem_Ioc.mp hd).1) (abs_nonneg _)
    _ ≤ D * (√(r:ℝ) * removalHarm r) := mul_le_mul_of_nonneg_left (removalRoot_le r) hD
    _ = _ := by unfold D; rw [sqrt_mul (by positivity)]; ring

end PrimeGeometry.Layers
