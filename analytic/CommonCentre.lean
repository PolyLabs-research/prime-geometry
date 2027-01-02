module

public import CommonRows

/-!
# One common distribution of run lengths

In this module the starting point is zero and the length varies.
Averaging the squares of the class changes gives the mean square
of the translated reading plus an exact term at the starting point.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem zero_mean_square (s : List ℕ) (f : ℕ → ℝ) (c : ℝ) (b : ℕ)
    (h : pairMean s f b = 0) :
    pairMean s (fun t => (f t + c)^2) b = pairMean s (fun t => f t ^ 2) b + c^2 := by
  have he (t : ℕ) : (f t + c)^2 = f t ^ 2 + (2*c)*f t + c^2 := by ring
  simp only [he, pairMean_add, pairMean_const_mul, pairMean_constant, h, mul_zero, add_zero]

private theorem class_shift_mean (U b : ℕ) (F : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (h : ∀ u ∈ Ioc 0 U, ∀ t, F u (t+u) = -F u t) :
    let s := widthSteps (U^2)
    pairMean s (fun t => classSquare U (fun u => F u t + c u / 2)) b =
      pairMean s (fun t => (∑ u ∈ Ioc 0 U, F u t)^2) b + classSquare U c / 4 := by
  intro s
  rw [pairMean_classSquare U b F h]
  simp only [classSquare, pairMean_sum, sum_add_distrib, sum_div]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  let W := (Ioc 0 U).filter (fun u => padicValNat 2 u = k)
  have hz : pairMean s (fun t => ∑ u ∈ W, F u t) b = 0 := by
    rw [pairMean_sum]
    refine sum_eq_zero fun u hu => ?_
    have hu' := (mem_filter.mp hu).1
    refine pairMean_antiperiod s (F u) u b ?_ (h u hu')
    obtain ⟨hp,hU⟩ := mem_Ioc.mp hu'
    simp only [s, widthSteps, mem_toList, mem_Ioc]
    exact ⟨hp,hU.trans (Nat.le_self_pow (by decide : 2 ≠ 0) U)⟩
  rw [zero_mean_square _ _ _ _ hz]
  congr 1
  rw [← sum_div, div_pow]
  norm_num

/-- A fixed starting point, with a common random length for every
width. The extra term is exactly one quarter of the class square
from the direct half-period test. -/
theorem common_length_identity (m a r d e b : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (hm : a*e ≤ m^2+1) :
    let U := 2*a*r
    let s := widthSteps (U^2)
    let T := translateReading m a r d e thetaError
    pairMean s (fun t => classSquare U (fun u => fullRun m a r d e t u 0)) b =
      pairMean s (fun t => T t ^ 2) b +
        classSquare U (fun u => fullRun m a r d e u u 0) / 4 := by
  intro U s T
  let F := centredRun m a r d e
  let c := fun u => fullRun m a r d e u u 0
  have hh := class_shift_mean U b F c (fun u hu t =>
    centredRun_flip m a r d e u t ha (hd.trans he.le) (mem_Ioc.mp hu).1)
  have hs (t : ℕ) : (∑ u ∈ Ioc 0 U, F u t) = T t :=
    centredRun_sum m a r d e t ha hl hd he hg hm
  have hr (u t : ℕ) : F u t + c u / 2 = fullRun m a r d e t u 0 := sub_add_cancel _ _
  simp only [hs, hr] at hh
  exact hh

open Filter Real

/-- The original first group is controlled by the signed totals for
the powers of two, with an arbitrarily small relocation error. No
first-reversal or waiting-time hypothesis occurs in this bound. -/
theorem shiftedBand_half_classes (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let a := 15 * overlapLevel m
      let r := shiftDepth m a
      ∃ d e : ℕ, FrontPair r d e ∧ a*e ≤ (a+1)*d ∧ e ≤ 2*r ∧
        |shiftedBand m a r thetaError| ≤ ε * (m * log (m:ℝ)^2) +
          groupCost (2*a*r) (padicValNat 2) (fun u => fullRun m a r d e u u 0) / 2 := by
  obtain ⟨_,_,hs⟩ := reversal_scale
  filter_upwards [front_relocation ε hε, front_eventually, eventually_ge_atTop 1, hs]
    with m hm hp hm' hlim
  obtain ⟨_,d,e,hde,hw,hf⟩ := hm
  obtain ⟨_,u,v,huv,_,hg,_⟩ := hp
  obtain ⟨rfl,rfl⟩ := frontPair_unique hde huv
  refine ⟨d,e,hde,hw,hg,?_⟩
  let a := 15 * overlapLevel m
  let r := shiftDepth m a
  have ha : 1 ≤ a := by unfold a overlapLevel; omega
  have hd := hde.1
  have he := hde.2.1
  have hcut : a*e ≤ m^2+1 := by
    have h₁ : a*e ≤ 2*a*r := by
      rw [Nat.mul_assoc 2, Nat.mul_left_comm 2]
      exact Nat.mul_le_mul_left a hg
    have h₂ : 2*a*r ≤ m := (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans hlim.1
    exact h₁.trans (h₂.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_succ _)))
  have ht := hf thetaError (fun _ _ => rfl)
  rw [← translateReading_zero _ _ _ _ _ hm' ha (by omega) (by omega) he (by omega) _
    (by simp [thetaError, Chebyshev.theta_zero])] at ht
  let T := translateReading m a r d e thetaError
  have hb := (groupCost_bounds (2*a*r) (padicValNat 2) (fun u => fullRun m a r d e u u 0)).1
  rw [halfRun_identity _ _ _ _ _ ha (by unfold a; omega) (by omega) he hg hcut,
    abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  have hu := abs_add_le (shiftedBand m a r thetaError - T 0) (T 0)
  rw [sub_add_cancel] at hu
  refine hu.trans (add_le_add ht ?_)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
  exact hb

end PrimeGeometry.Layers
