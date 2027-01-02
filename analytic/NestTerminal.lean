module

public import NestShift

/-!
# Keep the common endpoint together with the deepest intervals

A cut at depth j leaves signed totals for the common part and all
depths from j onward. The earlier layers only need signed estimates
across locations of a given valuation.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Filter Real

noncomputable def nestVector (m a A k l : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ p ∈ Icc a (2*a), nestShellWeight (padicValNat 2 p) k l *
    (nestJump m a p * nestDelta A p l x)

noncomputable def nestTerminal (m a r d e j T k : ℕ) (x : ℕ → ℝ) : ℝ :=
  nestRaw (2*a*r) (mergedWidth m a r d e) k * x (a*e) +
    2 * ∑ l ∈ Ico j T, nestVector m a (a*e) k l x

noncomputable def nestSize (m a A l : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ h ∈ (Icc a (2*a)).image (padicValNat 2), |nestLayer m a A l h x|

theorem nest_cut (m a r d e j T : ℕ) (x : ℕ → ℝ) (ha : a = 15 * overlapLevel m)
    (hr : r = shiftDepth m a) (hde : FrontPair r d e) (hg : e ≤ 2*r)
    (hgap : a*e ≤ (a+1)*d) (ht : a*e ≤ 2^T) (hj : j ≤ T) :
    nestPrice m d e x ≤
      (∑ k ∈ (Ioc 0 (2*a*r)).image (padicValNat 2), |nestTerminal m a r d e j T k x|) +
      2 * ∑ l ∈ range j, (if l = 0 then (1:ℝ) else 2^l-1) * nestSize m a (a*e) l x := by
  let s := (Ioc 0 (2*a*r)).image (padicValNat 2)
  have h : nestPrice m d e x =
      ∑ k ∈ s, |nestTerminal m a r d e j T k x +
        2 * ∑ l ∈ range j, nestVector m a (a*e) k l x| := by
    subst r
    subst a
    unfold nestPrice
    refine sum_congr rfl fun k _ => ?_
    rw [nest_reading m _ _ d e k T _ rfl hde hg hgap ht]
    unfold nestTerminal nestVector
    rw [← sum_range_add_sum_Ico _ hj]
    ring_nf
  rw [h]
  refine (sum_le_sum fun k _ => abs_add_le _ _).trans ?_
  rw [sum_add_distrib]
  simp only [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),← mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (sum_le_sum fun k _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun l _ => nest_layer_cost s m a (a*e) l x

theorem nest_signed_test (f : ℕ → ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ m : ℕ in atTop,
      let a := 15 * overlapLevel m
      let r := shiftDepth m a
      let x := f m
      ∀ d e, FrontPair r d e →
      ∃ j T : ℕ, j ≤ T ∧ a*e ≤ 2^T ∧ ∃ B : ℝ, 0 ≤ B ∧
        (∀ l ∈ range j, nestSize m a (a*e) l x ≤ B / √((2:ℝ)^l)) ∧
        (∑ k ∈ (Ioc 0 (2*a*r)).image (padicValNat 2), |nestTerminal m a r d e j T k x|) +
          8 * B * √((2:ℝ)^j) ≤ C * (m * log (m:ℝ)^2)) :
    ClassBounded (fun m d e => nestPrice m d e (f m)) := by
  refine ⟨C,hc,?_⟩
  filter_upwards [h,front_eventually] with m hm hf
  intro d e hde
  obtain ⟨_,p,q,hpq,_,hg,hgap,_⟩ := hf
  obtain ⟨rfl,rfl⟩ := frontPair_unique hde hpq
  obtain ⟨j,T,hj,ht,B,hb,hs,hbound⟩ := hm d e hde
  have he := nest_geometric (2^j) j _ (show 0 < (2:ℕ)^j by positivity)
    hb hs (by
      intro l hl hle
      have hlt := Nat.pow_lt_pow_right (by decide : (1:ℕ) < 2) (mem_range.mp hl)
      omega)
  push_cast at he
  exact (nest_cut m _ _ d e j T (f m) rfl rfl hde hg hgap ht hj).trans
    ((add_le_add le_rfl he).trans hbound)

end PrimeGeometry.Layers
