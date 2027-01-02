module

public import NestTerminal

/-!
# Restore prime powers in the endpoint test

The difference between ψ and θ costs O(√n) per sample. Summing all
changes with their actual coefficients costs o(m log² m). This
comparison holds for the full class costs, independently of the
behaviour seen at any finite set of depths.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset Filter

noncomputable def nestPsi (m b : ℕ) : ℝ :=
  Chebyshev.psi (↑(m^2/b) : ℝ) - (↑(m^2/b) : ℝ)

noncomputable def nestPsiCost (m d e : ℕ) : ℝ :=
  nestPrice m d e (nestPsi m)

theorem nest_theta_price (m d e : ℕ) (he : 1 ≤ e) :
    nestPrice m d e (fun b => thetaError (m^2/b)) = endpointCost m d e := by
  have ha : 1 ≤ 15 * overlapLevel m := by unfold overlapLevel; omega
  unfold nestPrice endpointCost groupCost
  refine sum_congr rfl fun k _ => ?_
  rw [repeat_exact _ _ _ _ _ (Nat.mul_pos ha he)]

theorem nest_powers_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ d e, FrontPair (shiftDepth m (15*overlapLevel m)) d e →
      |nestPsiCost m d e - endpointCost m d e| ≤ ε * (m * log (m:ℝ)^2) := by
  obtain ⟨C,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hC : 0 ≤ C := by simpa [Chebyshev.psi_one, Chebyshev.theta_one] using hc 1
  filter_upwards [front_eventually,class_root_negligible (3*C) (by positivity) ε hε]
    with m hf hm
  intro d e hde
  obtain ⟨_,u,v,huv,_,hg,_⟩ := hf
  obtain ⟨rfl,rfl⟩ := frontPair_unique hde huv
  let a := 15*overlapLevel m
  let r := shiftDepth m a
  have ha : 1 ≤ a := by unfold a overlapLevel; omega
  have he : 1 ≤ e := by have := hde.2.1; omega
  have hr : 1 ≤ r := by have h : e ≤ 2*r := hg; omega
  rw [nestPsiCost,← nest_theta_price m d e he]
  refine (nest_price_change m d e _ _ hde hg (C*m) (by positivity) ?_).trans ?_
  · intro b hb _
    have hb' : 1 ≤ b := ha.trans hb
    rw [nestPsi,thetaError, sub_sub_sub_cancel_right,
      abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _))]
    refine (hc _).trans ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    have hh : (↑(m^2/b):ℝ) ≤ (↑(m^2):ℝ) / (b:ℝ) := Nat.cast_div_le
    refine (sqrt_le_sqrt hh).trans_eq ?_
    rw [Nat.cast_pow, sqrt_div (by positivity), sqrt_sq (by positivity)]
  · refine le_trans (le_of_eq ?_) (hm hr)
    ring

/-- The prime-power version and the original half-period question
have equivalent uniform bounds. -/
theorem nest_powers_iff : ClassBounded halfCost ↔ ClassBounded nestPsiCost := by
  rw [class_bounded_iff]
  have hb := nest_powers_negligible 1 zero_lt_one
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C+1,by positivity,?_⟩
    filter_upwards [hb,h] with m hm hc
    intro d e hde
    linarith [(abs_le.mp (hm d e hde)).2,hc d e hde]
  · rintro ⟨C,hC,h⟩
    refine ⟨C+1,by positivity,?_⟩
    filter_upwards [hb,h] with m hm hc
    intro d e hde
    linarith [(abs_le.mp (hm d e hde)).1,hc d e hde]

/-- A signed test that retains the terminal part of the prime-power
reading as one number per class. -/
theorem nest_psi_signed_test {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ m : ℕ in atTop,
      let a := 15 * overlapLevel m
      let r := shiftDepth m a
      let x := nestPsi m
      ∀ d e, FrontPair r d e →
      ∃ j T : ℕ, j ≤ T ∧ a*e ≤ 2^T ∧ ∃ B : ℝ, 0 ≤ B ∧
        (∀ l ∈ range j, nestSize m a (a*e) l x ≤ B / √((2:ℝ)^l)) ∧
        (∑ k ∈ (Ioc 0 (2*a*r)).image (padicValNat 2), |nestTerminal m a r d e j T k x|) +
          8 * B * √((2:ℝ)^j) ≤ C * (m * log (m:ℝ)^2)) :
    ClassBounded halfCost :=
  nest_powers_iff.mpr (nest_signed_test nestPsi hc h)

end PrimeGeometry.Layers
