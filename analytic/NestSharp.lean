module

public import NestConverse
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Calibrating the selected reading to RH

The selected class in the endpoint expansion reads 2E(y) − E(V).
Allowing m√(log m) for this unweighted reading gives an equivalence
to RH. The proposed class budget would allow only m / log m.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Filter

noncomputable def nestComparison (m e : ℕ) : ℝ :=
  2 * thetaError (m^2/nestDenom m e) - thetaError (m^2/(15*overlapLevel m*e))

def NestComparisonBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ d e, FrontPair (shiftDepth m (15*overlapLevel m)) d e →
      |nestComparison m e| ≤ C * (m * √(log (m:ℝ)))

private noncomputable def allowance (m : ℕ) := 1 + √(log (m:ℝ)) * log (m:ℝ)

private theorem allowance_ge (m : ℕ) : 1 ≤ allowance m :=
  le_add_of_nonneg_right (mul_nonneg (sqrt_nonneg _) (log_natCast_nonneg m))

private theorem allowance_mono : Monotone allowance := by
  intro a b hab
  by_cases ha : a = 0
  · simpa [ha,allowance] using allowance_ge b
  have hl := log_natCast_nonneg a
  have hl' := log_natCast_nonneg b
  unfold allowance
  gcongr

private theorem comparison_RH (h : NestComparisonBound) : RiemannHypothesis := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨d,e,h⟩ := nest_at_height
  have ht : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 2 ≤ n →
      |thetaError n| ≤ D * (nestScale n * allowance n) := by
    refine nest_cross allowance allowance_mono allowance_ge (fun m => nestDenom m (e m)) C hC ?_
    filter_upwards [h,hb] with m hm hb'
    obtain ⟨hf,_,hmono,hlo,hbs,ham,hl,hu,_⟩ := hm
    refine ⟨hmono,hlo,hbs.trans ham,hl,hu,m^2/(15*overlapLevel m*e m),
      Nat.div_le_div_left hbs (by omega),?_⟩
    change |nestComparison m (e m)| * log (m:ℝ) ≤ C * allowance m * m
    unfold allowance
    linarith only [mul_le_mul_of_nonneg_right (hb' _ _ hf) (log_natCast_nonneg m),
      show 0 ≤ C*m by positivity]
  obtain ⟨D,hD,hd⟩ := ht
  apply theta_scale_iff_RH.mp
  refine ⟨5*D,by positivity,fun n hn => ?_⟩
  have hl : 1/2 ≤ log (n:ℝ) := by
    linarith [log_two_gt_d9,log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ n by exact_mod_cast hn)]
  have hs : √(log (n:ℝ)) ≤ 2 * log (n:ℝ) := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [sq_sqrt (by linarith)]
    nlinarith
  have h' : √(log (n:ℝ)) * allowance n ≤ 5 * log (n:ℝ)^2 := by
    unfold allowance
    rw [mul_add, ← mul_assoc, mul_self_sqrt (log_natCast_nonneg n)]
    nlinarith
  refine (hd n hn).trans ?_
  unfold nestScale
  linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ D * √(n:ℝ) by positivity)]

private theorem comparison_sample {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ n : ℕ, 2 ≤ n → |thetaError n| ≤ D * (√(n:ℝ) * log (n:ℝ)^2))
    {m b : ℕ} (hm : 2 ≤ m) (hb : 2 ≤ b) (hbm : b ≤ m) (hl : log (m:ℝ)^3 ≤ b) :
    |thetaError (m^2/b)| ≤ 4*D * (m * √(log (m:ℝ))) := by
  let n := m^2/b
  have hn : m ≤ n := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr
    rw [sq]; exact Nat.mul_le_mul_left _ hbm
  have hlm := log_natCast_nonneg m
  have hln := log_natCast_nonneg n
  have hlog : log (n:ℝ) ≤ 2 * log (m:ℝ) := by
    have ht := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (show 0 < n by omega))
      (Nat.cast_le (α := ℝ) |>.mpr (show n ≤ m^2 from Nat.div_le_self _ _))
    rw [Nat.cast_pow, log_pow] at ht
    simpa using ht
  have hsc : √(n:ℝ) * log (m:ℝ)^2 ≤ m * √(log (m:ℝ)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity),mul_pow, sq_sqrt hlm]
    have hnb : (n:ℝ)*b ≤ (m:ℝ)^2 := by exact_mod_cast (Nat.div_mul_le_self (m^2) b)
    have h₀ := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)).trans hnb
    linarith only [mul_le_mul_of_nonneg_right h₀ hlm]
  calc
    _ ≤ _ := h n (hm.trans hn)
    _ ≤ D * (√(n:ℝ) * (2 * log (m:ℝ))^2) := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hsc hd]

/-- RH is equivalent to the selected comparison on its natural scale.
Both implications are conditional. -/
theorem nest_comparison_iff_RH : NestComparisonBound ↔ RiemannHypothesis := by
  refine ⟨comparison_RH,?_⟩
  intro hrh
  obtain ⟨D,hd,h⟩ := theta_scale_iff_RH.mpr hrh
  obtain ⟨d,e,h₀⟩ := nest_at_height
  refine ⟨12*D,by positivity,?_⟩
  filter_upwards [h₀,eventually_ge_atTop 2] with m hm hm'
  intro u v huv
  obtain ⟨hf,_,_,hb,hbs,ham,hl,_,_⟩ := hm
  obtain ⟨rfl,rfl⟩ := frontPair_unique huv hf
  have hy := comparison_sample hd h hm' hb (hbs.trans ham) hl
  have hv := comparison_sample hd h hm' (hb.trans hbs) ham
    (hl.trans (Nat.cast_le.mpr hbs))
  unfold nestComparison
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hy,hv]

end PrimeGeometry.Layers
