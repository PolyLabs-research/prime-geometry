module

public import ReversalWide
public import ReversalBound

/-!
# A uniform boundary estimate on a growing prefix of the rows

Keep the bands ae ≤ t < b, where 4ar ≤ b ≤ m. One step on the
discarded prefix costs at most a constant times m/b times the
square-root saving. The same estimate summed over x steps is useful
when the first reversal comes early.
-/

public section

namespace PrimeGeometry.Layers

open Finset Filter Real

private theorem prefix_hits (m u x b U : ℕ) (hu : 1 ≤ u) (hu' : u ≤ U)
    (hm : U^5 ≤ m) (hb : 2*U ≤ b) (hbm : b ≤ m) :
    (u:ℝ) * ((Ioc 0 (m^2/b)).filter (fun j => u ∣ m^2/j + x)).card ≤
      25 * ((m:ℝ)/b) * m * (1 + log (U:ℝ)) := by
  have hb' : 1 ≤ b := by omega
  have hlo : m ≤ m^2/b := by
    rw [Nat.le_div_iff_mul_le hb', sq]
    exact Nat.mul_le_mul_left m hbm
  have h₁ := quotientHits_bound m u x hu ((Nat.pow_le_pow_left hu' _).trans hm)
  have h₂ : (u:ℝ) * ((Ioc m (m^2/b)).filter (fun j => u ∣ m^2/j + x)).card ≤
      4 * (↑(m^2/b) : ℝ) := by exact_mod_cast quotientHits_wide m u x b hu (by omega) hbm
  have h₃ : (↑(m^2/b) : ℝ) ≤ (m:ℝ)/b*m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast (show m^2/b*b ≤ m*m by rw [← sq]; exact Nat.div_mul_le_self _ _)

  have h₅ := log_natCast_nonneg U
  have h₆ := log_le_log (by positivity : (0:ℝ) < u) (Nat.cast_le.mpr hu')
  have hs : ((Ioc 0 (m^2/b)).filter (fun j => u ∣ m^2/j + x)).card ≤
      (quotientHits m u x).card + ((Ioc m (m^2/b)).filter (fun j => u ∣ m^2/j + x)).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro j
    simp only [quotientHits, mem_filter, mem_Ioc, mem_union]
    rintro ⟨⟨hj,hk⟩,hu⟩
    by_cases h : j ≤ m
    · exact Or.inl ⟨⟨hj,h⟩,hu⟩
    · exact Or.inr ⟨⟨by omega,hk⟩,hu⟩
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (Nat.cast_nonneg (α := ℝ) u)).trans ?_
  rw [Nat.cast_add, mul_add]
  calc
    _ ≤ 21 * m * (1 + log (u:ℝ)) + 4 * (↑(m^2/b) : ℝ) := add_le_add h₁ h₂
    _ ≤ 21 * ((m:ℝ)/b*m) * (1 + log (U:ℝ)) + 4 * ((m:ℝ)/b*m) := by
      have := log_natCast_nonneg u
      have h₇ := (Nat.cast_le (α := ℝ) |>.mpr hlo).trans h₃
      gcongr
    _ ≤ _ := by linarith only [mul_nonneg (by positivity : 0 ≤ (m:ℝ)/b*m) h₅]

theorem stepRows_prefix (m a r d e x b : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (hm : (2*a*r)^5 ≤ m)
    (hb : 2*(2*a*r) ≤ b) (hbm : b ≤ m) :
    stepRows m a r d e x (m^2/b) ≤ 3 * ((m:ℝ)/b) * stepAllowance m a r := by
  have hm' : 0 < m := by nlinarith
  have hlm := log_natCast_nonneg m
  have hlu := log_natCast_nonneg (2*a*r)
  have hlb := log_natCast_nonneg (m^2/b)
  have h₁ : 1 + log (↑(m^2/b) : ℝ) ≤ 2*(1 + log (m:ℝ)) := by
    have hb' : 1 ≤ b := by nlinarith
    have hp : m ≤ m^2/b := by
      rw [Nat.le_div_iff_mul_le hb', sq]
      exact Nat.mul_le_mul_left m hbm
    have h := log_le_log (by exact_mod_cast hm'.trans_le hp : (0:ℝ) < ↑(m^2/b))
      (Nat.cast_le.mpr (Nat.div_le_self (m^2) b))
    rw [Nat.cast_pow, log_pow] at h
    norm_num at h
    linarith
  rw [stepRows, stepAllowance, mul_left_comm (3 * _)]
  apply boundaryWeight_mass m a r d e ha hl hd he hg _ (fun j => m^2/j+x)
    (fun j => thetaError j - thetaError (j-1)) (by positivity)
  intro u hu hu'
  refine (dilatedSign_count m u x _).trans ?_
  rw [le_div_iff₀ (by positivity), mul_comm _ (u:ℝ), ← mul_assoc]
  refine (mul_le_mul (prefix_hits m u x b _ hu hu' hm hb hbm) h₁
    (by positivity) (by positivity)).trans ?_
  linarith only [show 0 ≤ ((m:ℝ)/b)*m*(1+log (↑(2*a*r):ℝ))*(1+log (m:ℝ)) by positivity]

/-- Subtract the pre-crossing magnitude to measure just the overshoot.
Replacing the last step by its upper bands costs only one prefix charge. -/
theorem reversal_excess_error (m a r d e b x : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (he : d < e)
    (hb : a*e ≤ b) (hx : 1 ≤ x) (hr : FirstReversal (translateReading m a r d e thetaError) x) :
    let T := translateReading m a r d e thetaError
    |(|boundaryReading m a r d e thetaError x| - (|T 0| + |upperJump m a r d e b x| - |T (x-1)|))| ≤
      stepRows m a r d e x (m^2/b) := by
  intro T
  have h := (abs_abs_sub_abs_le_abs_sub _ _).trans (upperJump_error m a r d e b x ha hd he hb hx)
  rw [firstReversal_last_step_eq hr] at h
  rw [← translateReading_sub _ _ _ _ _ _ ha hd he, firstReversal_abs_sub hr]
  unfold T
  convert h using 2
  ring

/-- Discard all rows through m²/b. The first estimate adds the costs
of x steps. At a positive first reversal, the second estimate charges
only one step and is independent of the waiting time. -/
theorem reversal_window :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      let a := 15 * overlapLevel m
      let r := shiftDepth m a
      ∀ d e b x : ℕ, 1 ≤ d → d < e → e ≤ 2*r → 2*(2*a*r) ≤ b → b ≤ m →
        let T := translateReading m a r d e thetaError
        let D := boundaryReading m a r d e thetaError x
        let B := C * ((m:ℝ)/b) * (m * log (m:ℝ)^2)
        stepRows m a r d e x (m^2/b) * √(overlapCut m:ℝ) ≤ B ∧
        |D - upperChange m a r d e b x| * √(overlapCut m:ℝ) ≤ x * B ∧
        (1 ≤ x → FirstReversal T x →
          |(|D| - (|T 0| + |upperJump m a r d e b x| - |T (x-1)|))| * √(overlapCut m:ℝ) ≤ B) := by
  obtain ⟨C,hc,h⟩ := reversal_scale
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [h] with m hm
  intro a r d e b x hd he hg hb hbm T D B
  have ha : 1 ≤ a := by unfold a overlapLevel; omega
  have hl : 5*overlapLevel m ≤ a := by unfold a; omega
  have hcut : a*e ≤ b := by
    have hle : a*e ≤ 2*a*r := by
      rw [Nat.mul_assoc 2 a r, Nat.mul_left_comm 2 a r]
      exact Nat.mul_le_mul_left a hg
    omega
  have hs (y : ℕ) : stepRows m a r d e y (m^2/b) * √(overlapCut m:ℝ) ≤ B := by
    refine (mul_le_mul_of_nonneg_right (stepRows_prefix m a r d e y b ha hl hd he hg hm.1
      hb hbm) (sqrt_nonneg _)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hm.2
      (by positivity : (0:ℝ) ≤ 3*((m:ℝ)/b))).trans_eq (by unfold B; ring)
  refine ⟨hs x,?_,fun hx hr => (mul_le_mul_of_nonneg_right
    (reversal_excess_error m a r d e b x ha hd he hcut hx hr) (sqrt_nonneg _)).trans (hs x)⟩
  refine (mul_le_mul_of_nonneg_right (upperChange_error m a r d e b x ha hd he hcut)
    (sqrt_nonneg _)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun i _ => hs i)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]

end PrimeGeometry.Layers
