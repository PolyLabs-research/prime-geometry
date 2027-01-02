module

public import ClassMass

/-!
# Removing the complete alternating contributions

The square root of the largest width costs O(K^(3/2)). The two
harmonic factors cost four powers of 1 + log K. The existing
sixth-power estimate leaves two powers to spare.
-/

public section

namespace PrimeGeometry.Layers

open Real Filter Finset

/-- The scalar estimate behind the alternating sums also absorbs
other perturbations of square-root size. -/
theorem class_root_negligible (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let a := 15 * overlapLevel m
      let r := shiftDepth m a
      1 ≤ r → 2 * ((12 * removalHarm (overlapCut m) * removalHarm r + 2) *
        (C * m * √(↑(2*a*r):ℝ))) ≤ ε * (m * log (m:ℝ)^2) := by
  obtain ⟨D,hD,hk⟩ := shift_scale
  let B := 2*974*C*2*D*15^2
  have hK : Tendsto (fun m : ℕ => (overlapCut m:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun m : ℕ => log (m:ℝ)) (fun m => ?_)
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hl : log (m:ℝ) ≤ (overlapLevel m:ℝ) := by
      simpa [overlapLevel] using (Nat.lt_floor_add_one (log (m:ℝ))).le
    exact hl.trans (Nat.cast_le.mpr (by unfold overlapCut overlapLevel; omega))
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_log_atTop.comp hK).eventually (eventually_ge_atTop (B/ε))]
    with m hm hlog
  intro a r hr
  let k := overlapCut m
  have ha : 1 ≤ a := by unfold a overlapLevel; omega
  have hk' : 1 ≤ k := by unfold k overlapCut overlapLevel; omega
  have har : a*r ≤ k^3 := (Nat.mul_div_le (shiftLimit m) a).trans (min_le_left _ _)
  have hw := reversal_harmonic k r hk' hr ((Nat.le_mul_of_pos_left r ha).trans har)
  have hroot : √(↑(2*a*r):ℝ) ≤ 2 * √((k:ℝ)^3) := by
    have hb : (↑(2*a*r):ℝ) ≤ 4*(k:ℝ)^3 := by
      exact_mod_cast (show 2*a*r ≤ 4*k^3 by rw [Nat.mul_assoc]; omega)
    refine (sqrt_le_sqrt hb).trans_eq ?_
    rw [sqrt_mul (by norm_num)]
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  let L := 1 + log (k:ℝ)
  have hL : 1 ≤ L := le_add_of_nonneg_right (log_natCast_nonneg k)
  have hB : B ≤ ε * L^2 := by
    have hlog' : B/ε ≤ log (k:ℝ) := hlog
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (hlog'.trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hL (by decide : 2 ≠ 0))))
  have ht : 0 ≤ log (k:ℝ) := log_natCast_nonneg k
  apply le_of_mul_le_mul_right _ (by unfold L; positivity : 0 < L^2)
  have hsq : (k:ℝ)^2 ≤ (15*log (m:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (overlapCut_bound m hm) 2
  calc
    _ ≤ 2 * (974*L^4 * (C*m*(2*√((k:ℝ)^3)))) * L^2 := by
      have : 0 ≤ L := zero_le_one.trans hL
      gcongr
    _ = (2*974*C*2*m) * (√((k:ℝ)^3) * (1 + log (k:ℝ))^6) := by unfold L; ring
    _ ≤ (2*974*C*2*m) * (D * (15*log (m:ℝ))^2) :=
      mul_le_mul_of_nonneg_left ((hk k hk').trans (mul_le_mul_of_nonneg_left hsq hD)) (by positivity)
    _ = B * (m * log (m:ℝ)^2) := by unfold B; ring
    _ ≤ ε * L^2 * (m * log (m:ℝ)^2) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := by ring

/-- Even charging every width separately, the complete alternating
sums cost a vanishing fraction of m log² m. -/
theorem class_alt_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let a := 15 * overlapLevel m
      let r := shiftDepth m a
      ∀ d e : ℕ, 1 ≤ d → d < e → e ≤ 2*r →
        2 * (∑ u ∈ Ioc 0 (2*a*r), |mergedWidth m a r d e u * alt (m^2/u) thetaError|) ≤
          ε * (m * log (m:ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := alt_theta_root
  filter_upwards [class_root_negligible C hC ε hε] with m hm
  intro a r d e hd he hg
  have ha : 1 ≤ a := by unfold a overlapLevel; omega
  have hl : 5*overlapLevel m ≤ a := by unfold a; omega
  exact (mul_le_mul_of_nonneg_left
    (class_alt_mass m a r d e ha hl hd he hg hC h) (by norm_num : (0:ℝ) ≤ 2)).trans
    (hm (show 1 ≤ r by omega))

end PrimeGeometry.Layers
