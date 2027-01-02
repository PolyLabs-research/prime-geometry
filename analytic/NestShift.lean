module

public import NestBlock

/-!
# Stability under changes to the nested samples

Only the samples between the first band location and the common
endpoint matter. A bound on their differences transfers to the
difference of the full costs by collecting one width at a time.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real

/-- Total price of the class readings for an arbitrary sample function. -/
noncomputable def nestPrice (m d e : ℕ) (x : ℕ → ℝ) : ℝ :=
  let a := 15*overlapLevel m
  let r := shiftDepth m a
  ∑ k ∈ (Ioc 0 (2*a*r)).image (padicValNat 2),
    |repeatReading (2*a*r) (a*e) (mergedWidth m a r d e) k x|

private noncomputable def nestQuotient (A : ℕ) (x : ℕ → ℝ) (u : ℕ) : ℝ :=
  (-1:ℝ)^((A-1)/u) * x A +
    2 * ∑ q ∈ Ioc 0 ((A-1)/u), (-1:ℝ)^(q+1) * x (u*q)

private theorem nest_collected (m d e : ℕ) (x : ℕ → ℝ) :
    let a := 15*overlapLevel m
    let r := shiftDepth m a
    nestPrice m d e x = groupCost (2*a*r) (padicValNat 2)
      (fun u => mergedWidth m a r d e u * nestQuotient (a*e) x u) := by
  intro a r
  unfold nestPrice groupCost
  refine sum_congr rfl fun k _ => congrArg abs ?_
  exact repeat_collect _ _ _ _ _

private theorem nest_quotient_change (a A u : ℕ) (x y : ℕ → ℝ)
    (ha : 1 ≤ a) (hA : a ≤ A) (hu : a ≤ u) (hu' : u ≤ 2*A)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ b : ℕ, a ≤ b → b ≤ A → |x b - y b| ≤ B / √(b:ℝ)) :
    |nestQuotient A x u - nestQuotient A y u| ≤ 6 * B * √(A:ℝ) / (u:ℝ) := by
  let t := (A-1)/u
  have hq : |∑ q ∈ Ioc 0 t, (-1:ℝ)^(q+1) * (x (u*q) - y (u*q))| ≤
      B * (∑ q ∈ Ioc 0 t, 1 / √(↑(u*q):ℝ)) := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hqt => ?_)
    obtain ⟨h₀,h₁⟩ := mem_Ioc.mp hqt
    have h₂ := Nat.mul_le_mul_left u h₁
    have h₃ : u*t ≤ A-1 := Nat.mul_div_le _ _
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← mul_div_assoc, mul_one]
    exact h _ (hu.trans (Nat.le_mul_of_pos_right _ h₀)) (by omega)
  unfold nestQuotient
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
    abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine (add_le_add (h A hA le_rfl) (mul_le_mul_of_nonneg_left hq (by norm_num))).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (class_root_sum A u (ha.trans hu) (ha.trans hA) hu') hb).trans_eq (by ring))
  unfold t
  ring

/-- An inverse square root envelope for the change in samples controls
the change in the cost of all classes together. -/
theorem nest_price_change (m d e : ℕ) (x y : ℕ → ℝ) :
    let a := 15*overlapLevel m
    let r := shiftDepth m a
    FrontPair r d e → e ≤ 2*r → ∀ B : ℝ, 0 ≤ B →
    (∀ b : ℕ, a ≤ b → b ≤ a*e → |x b - y b| ≤ B / √(b:ℝ)) →
    |nestPrice m d e x - nestPrice m d e y| ≤
      (12 * removalHarm (overlapCut m) * removalHarm r + 2) * (6 * B * √(↑(2*a*r):ℝ)) := by
  intro a r hde hg B hb h
  have ha : 1 ≤ a := by unfold a overlapLevel; omega
  have hl : 5*overlapLevel m ≤ a := by unfold a; omega
  have hd := hde.1
  have he := hde.2.1
  have hA : a ≤ a*e := Nat.le_mul_of_pos_right _ (by omega)
  have hU : 2*a*r ≤ 2*(a*e) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have htop : a*e ≤ 2*a*r := by
    rw [Nat.mul_assoc 2, Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left a hg
  rw [nest_collected, nest_collected]
  refine (groupCost_change _ _ _ _).trans ?_
  simp_rw [← mul_sub]
  refine class_width_mass m a r d e ha hl (by omega) he hg
    (fun u => nestQuotient (a*e) x u - nestQuotient (a*e) y u) (by positivity) ?_
  intro u hu hu'
  refine (nest_quotient_change a (a*e) u x y ha hA hu (hu'.trans hU) hb h).trans ?_
  gcongr

end PrimeGeometry.Layers
