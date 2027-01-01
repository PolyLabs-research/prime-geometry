module

public import FrontCopies
public import FrontPrice
public import FrontParity

/-!
# Removing the first interval from the data needed for the first group

The signed sum on the interval before the second copy enters has
a replacement supported entirely below it. The absolute error
of that move divided by m log² m goes to zero.
-/

public section

namespace PrimeGeometry.Layers

open Filter Real

theorem front_replacement_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ m : ℕ in atTop,
      let l := overlapLevel m
      let a := 15*l
      let r := shiftDepth m a
      a < shiftLimit m ∧ ∃ d e : ℕ, FrontPair r d e ∧ a*e ≤ (a+1)*d ∧ e ≤ 2*r ∧
        |frontReading m a r d e - frontCopies m a d e thetaError| * √(l:ℝ) ≤
          D * (m * log (m:ℝ)^2) := by
  obtain ⟨C,hc,h⟩ := alt_theta_root
  refine ⟨150*C,by positivity,?_⟩
  filter_upwards [front_eventually, eventually_ge_atTop 2] with m hm hm'
  obtain ⟨hs,d,e,hp,_,he,hg,hf⟩ := hm
  refine ⟨hs,d,e,hp,hg,he,?_⟩
  have ha : 1 ≤ 15*overlapLevel m := by unfold overlapLevel; omega
  have hx := front_remainder _ _ _ _ _ (by omega : 1 ≤ m) ha hp hf
  rw [shiftedBand_split _ _ _ _ _ ha hp, secondReading, add_sub_add_left_eq_sub] at hx
  rw [hx]
  exact front_price hc h m d e hm' hp he

/-- For all sufficiently large heights the first group can be read below
the isolated interval to any prescribed accuracy on the target scale. -/
theorem front_relocation (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let a := 15 * overlapLevel m
      let r := shiftDepth m a
      a < shiftLimit m ∧ ∃ d e : ℕ, FrontPair r d e ∧ a*e ≤ (a+1)*d ∧
        ∀ f : ℕ → ℝ, (∀ j, j ≤ m^2/(a*e) → f j = thetaError j) →
          |shiftedBand m a r thetaError - secondReading m a r d e f| ≤
            ε * (m * log (m:ℝ)^2) := by
  obtain ⟨D,hd,h⟩ := front_replacement_bound
  have hl : Tendsto (fun m : ℕ => (overlapLevel m:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun m : ℕ => log (m:ℝ)) (fun m => ?_)
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [overlapLevel] using (Nat.lt_floor_add_one (log (m:ℝ))).le
  filter_upwards [h, hl.eventually (eventually_ge_atTop ((D/ε)^2))] with m hm hb
  obtain ⟨hs,d,e,hp,hg,he,hq⟩ := hm
  refine ⟨hs,d,e,hp,hg,fun f hf => ?_⟩
  have ha : 1 ≤ 15*overlapLevel m := by unfold overlapLevel; omega
  have hd' := hp.1
  have he' := hp.2.1
  have hr : 0 < (overlapLevel m:ℝ) := by exact_mod_cast (Nat.succ_pos _ : 0 < overlapLevel m)
  rw [secondReading_congr m _ _ _ _ ha (by omega) he' (by omega) f thetaError hf,
    shiftedBand_split _ _ _ _ _ ha hp, secondReading, add_sub_add_left_eq_sub]
  have hb' : D ≤ √(overlapLevel m:ℝ) * ε := by
    rw [← div_le_iff₀ hε]
    exact (le_sqrt (by positivity) hr.le).mpr hb
  apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos hr)
  refine hq.trans ?_
  rw [mul_comm (ε * _), ← mul_assoc (√(overlapLevel m:ℝ)) ε]
  exact mul_le_mul_of_nonneg_right hb' (by positivity)

end PrimeGeometry.Layers
