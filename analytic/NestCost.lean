module

public import NestBand
public import NestMass

/-!
# Keep one signed total per starting valuation and shell depth

Different locations at the same depth can cancel before the cost of
the shell is charged. The weight of a whole shell is independent of
its starting location.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

noncomputable def nestLayer (m a A l h : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Icc a (2*a)).filter (fun p => padicValNat 2 p = h),
    nestJump m a p * nestDelta A p l x

theorem nest_by_class (m a A l k : ℕ) (x : ℕ → ℝ) :
    (∑ p ∈ Icc a (2*a), nestShellWeight (padicValNat 2 p) k l *
      (nestJump m a p * nestDelta A p l x)) =
    ∑ h ∈ (Icc a (2*a)).image (padicValNat 2),
      nestShellWeight h k l * nestLayer m a A l h x := by
  rw [← sum_fiberwise_of_maps_to (s := Icc a (2*a))
    (fun _ => mem_image_of_mem (padicValNat 2))]
  refine sum_congr rfl fun h _ => ?_
  rw [nestLayer,mul_sum]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem nest_layer_cost (s : Finset ℕ) (m a A l : ℕ) (x : ℕ → ℝ) :
    (∑ k ∈ s, |∑ p ∈ Icc a (2*a), nestShellWeight (padicValNat 2 p) k l *
      (nestJump m a p * nestDelta A p l x)|) ≤
    (if l = 0 then (1:ℝ) else 2^l-1) *
      ∑ h ∈ (Icc a (2*a)).image (padicValNat 2), |nestLayer m a A l h x| := by
  simp_rw [nest_by_class]
  refine (sum_le_sum fun k _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun h _ => ?_
  simp only [abs_mul, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (nest_mass s h l) (abs_nonneg _)

theorem nest_cost (m a r d e T : ℕ) (ha : a = 15 * overlapLevel m)
    (hr : r = shiftDepth m a)
    (hde : FrontPair r d e) (hg : e ≤ 2*r) (hgap : a*e ≤ (a+1)*d) (ht : a*e ≤ 2^T) :
    let U := 2*a*r
    let A := a*e
    let g := mergedWidth m a r d e
    let x := fun b => thetaError (m^2/b)
    endpointCost m d e ≤
      (∑ k ∈ (Ioc 0 U).image (padicValNat 2), |nestRaw U g k|) * |x A| +
      2 * ∑ l ∈ range T, (if l = 0 then (1:ℝ) else 2^l-1) *
        ∑ h ∈ (Icc a (2*a)).image (padicValNat 2), |nestLayer m a A l h x| := by
  intro U A g x
  let s := (Ioc 0 U).image (padicValNat 2)
  have hA : 1 ≤ a*e := Nat.mul_pos (by unfold overlapLevel at ha; omega : 1 ≤ a)
    (by have := hde.2.1; omega)
  let f := fun k l => ∑ p ∈ Icc a (2*a), nestShellWeight (padicValNat 2 p) k l *
    (nestJump m a p * nestDelta A p l x)
  have h : endpointCost m d e =
      ∑ k ∈ s, |nestRaw U g k * x A + 2 * ∑ l ∈ range T, f k l| := by
    subst r
    subst a
    unfold endpointCost groupCost
    refine sum_congr rfl fun k _ => ?_
    rw [repeat_exact _ _ _ _ _ hA, nest_reading m _ _ d e k T _ rfl hde hg hgap ht]
  rw [h]
  refine (sum_le_sum fun k _ => abs_add_le _ _).trans ?_
  rw [sum_add_distrib]
  simp only [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),← sum_mul,← mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (sum_le_sum fun k _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun l _ => nest_layer_cost s m a A l x

end PrimeGeometry.Layers
