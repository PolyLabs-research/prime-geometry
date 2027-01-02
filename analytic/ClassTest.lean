module

public import ClassSingle
public import ClassFamily
public import ClassHeights
public import ShiftLimit

/-!
# A necessary prime error test at arbitrarily large levels

If the class costs stay bounded on the target scale, the isolated class
forces |θ(V) - V| log m = O(m) at each sufficiently large height with
level three times a power of two. No bound on θ is assumed in deriving
the reduction.
-/

public section

namespace PrimeGeometry.Layers

open Real Filter

/-- A single coefficient of size 768s³ survives the endpoint grouping. -/
theorem class_family_lower :
    ∀ᶠ m : ℕ in atTop, ∀ n s d e : ℕ, s = 2^n → 2 ≤ s → overlapLevel m = 3*s →
      FrontPair (shiftDepth m (15*overlapLevel m)) d e →
      768*(s:ℝ)^3 * |thetaError (m^2/(15*overlapLevel m*e))| ≤ endpointCost m d e := by
  filter_upwards [shiftLimit_eventually,front_eventually] with m hlim hf
  intro n s d e hs hs' hL hde
  obtain ⟨_,x,y,hxy,he,_⟩ := hf
  obtain ⟨rfl,rfl⟩ := frontPair_unique hde hxy
  let a := 15*overlapLevel m
  let r := shiftDepth m a
  have hr : r = overlapCut m ^ 3 / (15*overlapLevel m) := by
    unfold r shiftDepth a
    rw [hlim]
  have he' : e ≤ r + 3*s := by
    have he₁ : e ≤ r + overlapLevel m / 4 := he
    omega
  obtain ⟨hu,hA,hle,hlt,hc⟩ := class_power_family m n s d e r hs hs' hL hr he'
  have h := class_single m d e _ _ hu (by have := hde.2.1; omega) hA hle hlt
  rwa [hc, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 768*(s:ℝ)^3)] at h

/-- Necessary estimate at every sufficiently large height of the specified levels. -/
theorem class_theta_necessary (h : ClassBounded halfCost) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ n s d e : ℕ, s = 2^n → 2 ≤ s → overlapLevel m = 3*s →
        FrontPair (shiftDepth m (15*overlapLevel m)) d e →
        |thetaError (m^2/(15*overlapLevel m*e))| * log (m:ℝ) ≤ C*m := by
  obtain ⟨C,hC,hb⟩ := class_bounded_iff.mp h
  refine ⟨C,hC,?_⟩
  filter_upwards [class_family_lower,hb,eventually_ge_atTop 2] with m hl hm hm'
  intro n s d e hs hs' hL hde
  have hx := (hl n s d e hs hs' hL hde).trans (hm d e hde)
  have hlog : 0 < log (m:ℝ) := log_pos (by exact_mod_cast (show 1 < m by omega))
  have hl' : log (m:ℝ) ≤ (overlapLevel m:ℝ) := by
    simpa [overlapLevel] using (Nat.lt_floor_add_one (log (m:ℝ))).le
  rw [hL] at hl'
  push_cast at hl'
  have hp : log (m:ℝ)^3 ≤ 768*(s:ℝ)^3 := by
    refine (pow_le_pow_left₀ hlog.le hl' 3).trans ?_
    nlinarith only [show 0 ≤ (s:ℝ)^3 by positivity]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < log (m:ℝ)^2)
  calc
    _ = log (m:ℝ)^3 * |thetaError (m^2/(15*overlapLevel m*e))| := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans hx |>.trans_eq (by ring)

/-- The same levels and the actual front pair occur beyond any height. -/
theorem class_family_unbounded (M : ℕ) :
    ∃ m n s d e : ℕ, M ≤ m ∧ s = 2^n ∧ 2 ≤ s ∧ overlapLevel m = 3*s ∧
      FrontPair (shiftDepth m (15*overlapLevel m)) d e ∧
      768*(s:ℝ)^3 * |thetaError (m^2/(15*overlapLevel m*e))| ≤ endpointCost m d e := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (class_family_lower.and front_eventually)
  obtain ⟨m,n,s,hm,hs,hs',hL⟩ := class_heights (max M N)
  obtain ⟨hl,_,d,e,hde,_⟩ := hN m (le_trans (le_max_right _ _) hm)
  exact ⟨m,n,s,d,e,(le_max_left _ _).trans hm,hs,hs',hL,hde,hl n s d e hs hs' hL hde⟩

end PrimeGeometry.Layers
