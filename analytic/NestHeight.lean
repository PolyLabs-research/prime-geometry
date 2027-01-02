module

public import NestLCM

/-!
# Passing between consecutive heights

Once the cubic cutoff is active, the old depth is constant on a
level. When the level increases, the new depth overtakes the whole
short window containing the first two survivors. The second
survivor can therefore be chosen nondecreasing in the height.
-/

public section

namespace PrimeGeometry.Layers

open Real Filter

private theorem nest_depth_step {l l' r r' : ℕ} (hl : 100 ≤ l) (hle : l ≤ l')
    (hr : r = (25*l^2 - 15*l + 2) / 3)
    (hr' : r' = (25*l'^2 - 15*l' + 2) / 3) :
    4*l^2 ≤ r ∧ r ≤ 9*l^2 ∧ (r = r' ∨ r + l/4 ≤ r') := by
  have hsq : 2*l ≤ l^2 := by nlinarith
  refine ⟨by omega,by omega,?_⟩
  rcases hle.eq_or_lt with h|h
  · left
    rw [hr, h, hr']
  · right
    have hd : l^2 + l + l' ≤ l'^2 := by nlinarith
    omega

/-- A single pair of functions for every large height. The second
index and the cutoff are both nondecreasing across level changes. -/
theorem nest_height :
    ∃ d e : ℕ → ℕ, ∀ᶠ m : ℕ in atTop,
      let l := overlapLevel m
      let a := 15*l
      let r := shiftDepth m a
      let a' := 15*overlapLevel (m+1)
      FrontPair r (d m) (e m) ∧ e m ≤ r + l/4 ∧ 4*l^2 ≤ r ∧ r ≤ 9*l^2 ∧
      a ≤ a' ∧ r ≤ shiftDepth (m+1) a' ∧ e m ≤ e (m+1) ∧ 2*a*r ≤ m ∧
      100 ≤ l ∧ log (m:ℝ) ≤ (l:ℝ) ∧ (l:ℝ) ≤ 3 * log (m:ℝ) := by
  classical
  have hchoose : ∀ r : ℕ, ∃ d e : ℕ, ∀ x y, FrontPair r x y → x = d ∧ y = e := by
    intro r
    by_cases h : ∃ d e, FrontPair r d e
    · obtain ⟨d,e,hde⟩ := h
      exact ⟨d,e,fun _ _ hp => frontPair_unique hp hde⟩
    · exact ⟨0,0,fun x y hp => (h ⟨x,y,hp⟩).elim⟩
  choose D E hDE using hchoose
  let R := fun m => shiftDepth m (15*overlapLevel m)
  have hfront : ∀ᶠ m : ℕ in atTop,
      FrontPair (R m) (D (R m)) (E (R m)) ∧ E (R m) ≤ R m + overlapLevel m/4 ∧
      R m = (25*(overlapLevel m)^2 - 15*overlapLevel m + 2)/3 := by
    filter_upwards [front_eventually,shiftLimit_eventually] with m hf hc
    obtain ⟨_,x,y,hxy,hy,_⟩ := hf
    obtain ⟨rfl,rfl⟩ := hDE (R m) x y hxy
    refine ⟨hxy,hy,?_⟩
    unfold R shiftDepth
    rw [hc,overlapCut,cubic_depth_formula (overlapLevel m) (Nat.succ_pos _)]
  have hlog : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨_,_,hsize⟩ := reversal_scale
  refine ⟨fun m => D (R m),fun m => E (R m),?_⟩
  filter_upwards [hfront,(tendsto_add_atTop_nat 1).eventually hfront,hsize,
    hlog.eventually (eventually_ge_atTop 100), eventually_ge_atTop 1] with m hf hf' hs hlogm hm
  have hlo : log (m:ℝ) ≤ (overlapLevel m:ℝ) := by
    simpa [overlapLevel] using (Nat.lt_floor_add_one (log (m:ℝ))).le
  have hl : 100 ≤ overlapLevel m := by exact_mod_cast hlogm.trans hlo
  have hle : overlapLevel m ≤ overlapLevel (m+1) := by
    apply Nat.succ_le_succ
    exact Nat.floor_mono (log_le_log (by positivity) (by exact_mod_cast Nat.le_succ m))
  obtain ⟨hrlo,hrhi,hstep⟩ := nest_depth_step hl hle hf.2.2 hf'.2.2
  have hmono : R m ≤ R (m+1) ∧ E (R m) ≤ E (R (m+1)) := by
    rcases hstep with heq|hgap
    · rw [heq]
      exact ⟨le_rfl,le_rfl⟩
    · have hgt := hf'.1.1.trans hf'.1.2.1
      exact ⟨(Nat.le_add_right _ _).trans hgap,(hf.2.1.trans hgap).trans hgt.le⟩
  refine ⟨hf.1,hf.2.1,hrlo,hrhi,Nat.mul_le_mul_left _ hle,hmono.1,hmono.2,
    (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans hs.1,hl,hlo,?_⟩
  rw [overlapLevel, Nat.cast_add, Nat.cast_one]
  linarith only [hlogm,Nat.floor_le (log_natCast_nonneg m)]

end PrimeGeometry.Layers
