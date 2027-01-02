module

public import ClassCut
public import ClassScale

/-!
# The endpoint test for bounded class totals

The absolute difference of two grouped costs is at most the cost of
their difference. This lets us remove the complete alternating sums
uniformly, including for the actual first surviving pair.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Filter Finset

theorem groupCost_change (U : ℕ) (key : ℕ → ℕ) (f g : ℕ → ℝ) :
    |groupCost U key f - groupCost U key g| ≤ ∑ u ∈ Ioc 0 U, |f u - g u| := by
  refine le_trans ?_ (groupCost_bounds U key (fun u => f u - g u)).2
  unfold groupCost
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [sum_sub_distrib]
  exact abs_abs_sub_abs_le_abs_sub _ _

/-- Total absolute cost of the signed half-period sums by valuation. -/
noncomputable def halfCost (m d e : ℕ) : ℝ :=
  let a := 15 * overlapLevel m
  let r := shiftDepth m a
  groupCost (2*a*r) (padicValNat 2) (fun u => fullRun m a r d e u u 0)

/-- Total cost after retaining just the endpoints in each class. -/
noncomputable def endpointCost (m d e : ℕ) : ℝ :=
  let a := 15 * overlapLevel m
  let r := shiftDepth m a
  groupCost (2*a*r) (padicValNat 2) (fun u =>
    mergedWidth m a r d e u * classEndpoint m (a*e) u)

theorem class_cut_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let a := 15 * overlapLevel m
      let r := shiftDepth m a
      ∀ d e : ℕ, 1 ≤ d → d < e → e ≤ 2*r →
        |halfCost m d e - endpointCost m d e| ≤ ε * (m * log (m:ℝ)^2) := by
  obtain ⟨_,_,hs⟩ := reversal_scale
  filter_upwards [class_alt_negligible ε hε, hs] with m hm hlim
  intro a r d e hd he hg
  have ha : 1 ≤ a := by unfold a overlapLevel; omega
  have hcut : a*e ≤ m^2+1 := by
    have h₁ : a*e ≤ 2*a*r := by
      rw [Nat.mul_assoc 2, Nat.mul_left_comm 2]
      exact Nat.mul_le_mul_left a hg
    have h₂ : 2*a*r ≤ m := (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans hlim.1
    exact h₁.trans (h₂.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_succ _)))
  unfold halfCost endpointCost
  refine (groupCost_change _ _ _ _).trans (le_trans (le_of_eq ?_) (hm d e hd he hg))
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have hu' := (mem_Ioc.mp hu).1
  rw [halfRun_cut m a r d e u ha (by omega) hu' hcut,
    show ∀ x y z : ℝ, x * (y - 2*z) - x*y = -(2*(x*z)) by intros; ring,
    abs_neg, abs_mul (2:ℝ), abs_of_pos (by norm_num : (0:ℝ) < 2)]

/-- Uniform boundedness on the original scale for the first surviving pair. -/
def ClassBounded (cost : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ d e, FrontPair (shiftDepth m (15*overlapLevel m)) d e →
      cost m d e ≤ C * (m * log (m:ℝ)^2)

theorem class_bounded_iff : ClassBounded halfCost ↔ ClassBounded endpointCost := by
  have hb : ∀ᶠ m : ℕ in atTop, ∀ d e, FrontPair (shiftDepth m (15*overlapLevel m)) d e →
      |halfCost m d e - endpointCost m d e| ≤ m * log (m:ℝ)^2 := by
    filter_upwards [class_cut_negligible 1 zero_lt_one, front_eventually] with m hm hf
    intro d e hde
    obtain ⟨_,u,v,huv,_,hg,_⟩ := hf
    obtain ⟨rfl,rfl⟩ := frontPair_unique hde huv
    simpa only [one_mul] using hm d e (by have := hde.1; omega) hde.2.1 hg
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C+1,by positivity,?_⟩
    filter_upwards [hb,h] with m hm hc
    intro d e hde
    linarith [(abs_le.mp (hm d e hde)).1,hc d e hde]
  · rintro ⟨C,hC,h⟩
    refine ⟨C+1,by positivity,?_⟩
    filter_upwards [hb,h] with m hm hc
    intro d e hde
    linarith [(abs_le.mp (hm d e hde)).2,hc d e hde]

end PrimeGeometry.Layers
