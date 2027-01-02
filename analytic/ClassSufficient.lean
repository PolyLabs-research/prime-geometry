module

public import ClassRoot
public import ClassQuotient
public import ClassBound

/-!
# A sufficient estimate on a short list of theta errors

All the endpoints needed for the class bound have denominator between
a and a*e. No estimate for larger denominators is required.
-/

public section

namespace PrimeGeometry.Layers

open Real Finset Filter

/-- Bound a width by summing its quotient endpoints. -/
theorem classEndpoint_bound (m a A u : ℕ) (ha : 1 ≤ a) (hA : a ≤ A) (hu : a ≤ u)
    (hu' : u ≤ 2*A) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ b : ℕ, a ≤ b → b ≤ A → |thetaError (m^2/b)| ≤ B / √(b:ℝ)) :
    |classEndpoint m A u| ≤ 6 * B * √(A:ℝ) / (u:ℝ) := by
  let t := (A-1)/u
  have hu₁ := ha.trans hu
  have hA₁ := ha.trans hA
  have hq : |∑ q ∈ Ioc 0 t, (-1:ℝ)^(q+1) * thetaError (m^2/(u*q))| ≤
      B * (∑ q ∈ Ioc 0 t, 1 / √(↑(u*q):ℝ)) := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hqt => ?_)
    obtain ⟨h₀,h₁⟩ := mem_Ioc.mp hqt
    have h₂ := Nat.mul_le_mul_left u h₁
    have h₃ : u*t ≤ A-1 := Nat.mul_div_le _ _
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← mul_div_assoc, mul_one]
    exact h _ (hu.trans (Nat.le_mul_of_pos_right _ h₀)) (by omega)
  rw [classEndpoint_quotient m A u hu₁ hA₁]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
    abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine (add_le_add (h A hA le_rfl) (mul_le_mul_of_nonneg_left hq (by norm_num))).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (class_root_sum A u hu₁ hA₁ hu') hb).trans_eq (by ring))
  unfold t
  ring

/-- Explicit finite bound with the same endpoint test for all widths. -/
theorem class_endpoint_upper (m d e : ℕ) :
    let a := 15*overlapLevel m
    let r := shiftDepth m a
    let k := overlapCut m
    FrontPair r d e → e ≤ 2*r → ∀ B : ℝ, 0 ≤ B →
    (∀ b : ℕ, a ≤ b → b ≤ a*e → |thetaError (m^2/b)| ≤ B / √(b:ℝ)) →
    endpointCost m d e ≤ 5844 * (B * √(↑(a*e):ℝ) * (1 + log (k:ℝ))^4) := by
  intro a r k hde hg B hb h
  have ha : 1 ≤ a := by unfold a overlapLevel; omega
  have hl : 5*overlapLevel m ≤ a := by unfold a; omega
  have hk : 1 ≤ k := by unfold k overlapCut overlapLevel; omega
  have hd := hde.1
  have he := hde.2.1
  have hr : 1 ≤ r := by omega
  have har : a*r ≤ k^3 := (Nat.mul_div_le (shiftLimit m) a).trans (min_le_left _ _)
  have hw := reversal_harmonic k r hk hr ((Nat.le_mul_of_pos_left r ha).trans har)
  have hA : a ≤ a*e := Nat.le_mul_of_pos_right _ (by omega)
  have hU : 2*a*r ≤ 2*(a*e) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hm := class_width_mass m a r d e ha hl (by omega) he hg (classEndpoint m (a*e))
    (by positivity : (0:ℝ) ≤ 6 * B * √(↑(a*e):ℝ))
    (fun u hu hu' => classEndpoint_bound m a (a*e) u ha hA hu (hu'.trans hU) hb h)
  refine ((groupCost_bounds _ _ _).2.trans hm).trans ?_
  refine (mul_le_mul_of_nonneg_right hw (by positivity : (0:ℝ) ≤ 6 * B * √(↑(a*e):ℝ))).trans_eq ?_
  ring

/-- It suffices to bound theta errors only at the sampled denominators. -/
theorem class_theta_sufficient {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ m : ℕ in atTop,
      let a := 15*overlapLevel m
      let k := overlapCut m
      ∀ d e, FrontPair (shiftDepth m a) d e → ∃ B : ℝ, 0 ≤ B ∧
        B * √(↑(a*e):ℝ) * (1 + log (k:ℝ))^4 ≤ C * (m * log (m:ℝ)^2) ∧
        ∀ b : ℕ, a ≤ b → b ≤ a*e → |thetaError (m^2/b)| ≤ B / √(b:ℝ)) :
    ClassBounded halfCost := by
  apply class_bounded_iff.mpr
  refine ⟨5844*C,by positivity,?_⟩
  filter_upwards [h,front_eventually] with m hm hf
  intro d e hde
  obtain ⟨_,x,y,hxy,_,hg,_⟩ := hf
  obtain ⟨rfl,rfl⟩ := frontPair_unique hde hxy
  obtain ⟨B,hb,hs,ht⟩ := hm d e hde
  rw [mul_assoc]
  exact (class_endpoint_upper m d e hde hg B hb ht).trans (mul_le_mul_of_nonneg_left hs (by norm_num))

end PrimeGeometry.Layers
