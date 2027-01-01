module

public import MixKernel
public import MixSpread

/-!
# A sign change within a finite distance

Only the arguments of the weights shift. The original prime rows stay
in place. At the first reversal the signed change bounds the starting
value, so one may stop at this reversal instead of estimating all shifts.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Filter Real Finset

/-- The first strictly opposite sign. A zero starting value needs no shift. -/
def FirstReversal (T : ℕ → ℝ) (x : ℕ) : Prop :=
  (T 0 = 0 ∧ x = 0) ∨ (T 0 * T x < 0 ∧ ∀ y < x, 0 ≤ T 0 * T y)

/-- Maximum distance reached by the pair averages for widths 1 through 2ar. -/
def shiftRadius (a r : ℕ) : ℕ := (2*a*r) * (2*a*r+1) / 2

theorem translateReading_opposite (m a r d e : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (he : d < e) (hg : e ≤ 2*r) (f : ℕ → ℝ)
    (hn : translateReading m a r d e f 0 ≠ 0) :
    ∃ x : ℕ, 0 < x ∧ x ≤ shiftRadius a r ∧
      translateReading m a r d e f 0 * translateReading m a r d e f x < 0 := by
  simpa only [widthSteps_sum, shiftRadius] using pairMean_opposite _ _
    (translateReading_mean m a r d e 0 ha hd he hg f) hn

theorem firstReversal_exists (m a r d e : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (he : d < e) (hg : e ≤ 2*r) (f : ℕ → ℝ) :
    ∃ x ≤ shiftRadius a r, FirstReversal (translateReading m a r d e f) x := by
  classical
  let T := translateReading m a r d e f
  by_cases hn : T 0 = 0
  · exact ⟨0, Nat.zero_le _, Or.inl ⟨hn,rfl⟩⟩
  obtain ⟨x,_,hx,h⟩ := translateReading_opposite m a r d e ha hd he hg f hn
  have ex : ∃ y, T 0 * T y < 0 := ⟨x,h⟩
  exact ⟨Nat.find ex, (Nat.find_min' ex h).trans hx, Or.inr ⟨Nat.find_spec ex,
    fun _ hy => le_of_not_gt (Nat.find_min ex hy)⟩⟩

theorem firstReversal_bound {T : ℕ → ℝ} {x : ℕ} (h : FirstReversal T x) :
    |T 0| ≤ |T x - T 0| := by
  rcases h with ⟨hz,_⟩ | ⟨hs,_⟩
  · rw [hz, abs_zero]
    exact abs_nonneg _
  rcases mul_neg_iff.mp hs with ⟨hp,hm⟩ | ⟨hm,hp⟩
  · rw [abs_of_pos hp, abs_of_neg (sub_neg.mpr (hm.trans hp))]
    linarith
  · rw [abs_of_neg hm, abs_of_pos (sub_pos.mpr (hm.trans hp))]
    linarith

/-- A sixth power in the logarithmic cutoff suffices for the search. -/
theorem shiftRadius_le (m a : ℕ) :
    shiftRadius a (shiftDepth m a) ≤ (overlapCut m)^3 * (2*(overlapCut m)^3 + 1) := by
  have h : a * shiftDepth m a ≤ (overlapCut m)^3 :=
    (Nat.mul_div_le (shiftLimit m) a).trans (min_le_left _ _)
  rw [shiftRadius, Nat.mul_assoc 2 a, Nat.mul_assoc 2, Nat.mul_div_cancel_left _ (by decide)]
  exact Nat.mul_le_mul h (Nat.succ_le_succ (Nat.mul_le_mul_left 2 h))

/-- The original shifted group can be bounded using the signed change
up to the first reversal, plus an arbitrarily small relocation cost. -/
theorem shiftedBand_first_reversal (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let a := 15 * overlapLevel m
      let r := shiftDepth m a
      ∃ d e x : ℕ, FrontPair r d e ∧ a*e ≤ (a+1)*d ∧ e ≤ 2*r ∧
        x ≤ shiftRadius a r ∧ FirstReversal (translateReading m a r d e thetaError) x ∧
        |shiftedBand m a r thetaError| ≤ ε * (m * log (m:ℝ)^2) +
          |translateReading m a r d e thetaError x - translateReading m a r d e thetaError 0| := by
  filter_upwards [front_relocation ε hε, front_eventually, eventually_ge_atTop 1]
    with m hm hp hm'
  obtain ⟨_,d,e,hde,hw,hf⟩ := hm
  obtain ⟨_,u,v,huv,_,hg,_⟩ := hp
  obtain ⟨rfl,rfl⟩ := frontPair_unique hde huv
  have ha : 1 ≤ 15 * overlapLevel m := by unfold overlapLevel; omega
  have hd := hde.1
  have he := hde.2.1
  obtain ⟨x,hx,hr⟩ := firstReversal_exists m _ _ d e ha (by omega) he hg thetaError
  refine ⟨d,e,x,hde,hw,hg,hx,hr,?_⟩
  have ht := hf thetaError (fun _ _ => rfl)
  rw [← translateReading_zero _ _ _ _ _ hm' ha (by omega) (by omega) he (by omega) _
    (by simp [thetaError, Chebyshev.theta_zero])] at ht
  have hb := firstReversal_bound hr
  let a := 15 * overlapLevel m
  let r := shiftDepth m a
  have hu := abs_add_le (shiftedBand m a r thetaError - translateReading m a r d e thetaError 0)
    (translateReading m a r d e thetaError 0)
  rw [sub_add_cancel] at hu
  exact hu.trans (add_le_add ht hb)

end PrimeGeometry.Layers
