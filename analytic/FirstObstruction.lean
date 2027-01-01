module

public import FirstWave
public import FirstRoot
public import PrimeBlocks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Why the equal first comparison cannot be inverted for general curves

A complex power annihilated by the continuous comparison grows strictly
between the target scale and the line. At least one real coordinate
must escape the target scale, even allowing for rounding of the endpoints.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Filter Asymptotics

private theorem log_power_gap {a b : ℝ} (hab : a < b) (r : ℝ) :
    (fun n : ℕ => (n:ℝ) ^ a * log (n:ℝ) ^ r) =o[atTop] fun n => (n:ℝ) ^ b := by
  have h := (isBigO_refl (fun x : ℝ => x ^ a) atTop).mul_isLittleO
    (isLittleO_log_rpow_rpow_atTop r (sub_pos.mpr hab))
  refine (h.comp_tendsto tendsto_natCast_atTop_atTop).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (n:ℝ) ^ a * (n:ℝ) ^ (b-a) = (n:ℝ) ^ b
  rw [← Real.rpow_add (by positivity), add_sub_cancel]

private theorem wave_norm (z : ℂ) (hpos : 1/2 < z.re) (n : ℕ) :
    ‖(n:ℂ)^z‖ = (n:ℝ)^z.re := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_nonneg
    (Nat.cast_nonneg _) (by linarith : z.re ≠ 0)]

/-- If both coordinates were small, their sum would bound the whole wave. -/
private theorem large_component (z : ℂ) (hpos : 1/2 < z.re) :
    ∃ P : ℂ →+ ℝ, (∀ w, |P w| ≤ ‖w‖) ∧ ¬ ScaleBound (fun n => P ((n:ℂ)^z)) := by
  by_cases hre : ScaleBound (fun n : ℕ => ((n:ℂ)^z).re)
  · refine ⟨Complex.imAddGroupHom, Complex.abs_im_le_norm, ?_⟩
    intro him
    obtain ⟨C,hC,h₁⟩ := hre
    obtain ⟨D,hD,h₂⟩ := him
    have hs : weight =o[atTop] (fun n : ℕ => (n:ℝ)^z.re) := by
      unfold weight
      simpa only [sqrt_eq_rpow, Real.rpow_two] using log_power_gap hpos 2
    have hw : ∀ᶠ n : ℕ in atTop, weight n ≠ 0 := by
      filter_upwards [eventually_ge_atTop 2] with n hn using (weight_pos hn).ne'
    apply hs.not_isBigO hw.frequently
    apply (scaleBound_iff_isBigO _).mp
    refine ⟨C+D, by positivity, fun n hn => ?_⟩
    dsimp only
    rw [← wave_norm z hpos, abs_of_nonneg (norm_nonneg _), add_mul]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h₁ n hn) (h₂ n hn))
  · exact ⟨Complex.reAddGroupHom, Complex.abs_re_le_norm, hre⟩

/-- Even a sublinear real error with bounded increments and bounded
first contrasts at every height can exceed the square-root log² scale. -/
theorem first_equal_obstruction :
    ∃ f : ℕ → ℝ, f 0 = 0 ∧ (f =o[atTop] fun n => (n:ℝ)) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |f (n+1) - f n| ≤ K) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, |contrast f N 1| ≤ C) ∧ ¬ ScaleBound f := by
  obtain ⟨z,hpos,hz,hroot⟩ := first_complex_root
  obtain ⟨P,hP,hl⟩ := large_component z hpos
  have hnz : z ≠ 0 := by intro h; norm_num [h] at hpos
  refine ⟨fun n => P ((n:ℂ)^z), ?_, ?_, ?_, ?_, hl⟩
  · simp [Complex.zero_cpow hnz]
  · have hsmall : (fun n : ℕ => (n:ℝ)^z.re) =o[atTop] fun n => (n:ℝ) := by
      simpa only [Real.rpow_zero, mul_one, Real.rpow_one] using log_power_gap hz 0
    refine (isBigO_of_le _ ?_).trans_isLittleO hsmall
    intro n
    rw [Real.norm_eq_abs, ← wave_norm z hpos, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hP _
  · refine ⟨max 1 ‖z‖, by positivity, fun n => ?_⟩
    rw [← map_sub]
    refine (hP _).trans ?_
    by_cases h : n = 0
    · simp [h, Complex.zero_cpow hnz]
    · have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have h₂ : (1:ℝ) ≤ (n:ℝ) + 1 := by linarith
      have ht := wave_lipschitz z hz.le h₂ h₁
      rw [add_sub_cancel_left, abs_one, mul_one] at ht
      push_cast at ht ⊢
      exact ht.trans (le_max_right _ _)
  · obtain ⟨C,hC,h⟩ := wave_rounded z hpos hz hroot
    refine ⟨C,hC, fun N => ?_⟩
    have ht := (hP _).trans (h N)
    rw [two_mul, map_sub, map_sub, map_add, ← two_mul] at ht
    unfold contrast
    norm_num only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    rw [sub_right_comm]
    exact ht

/-- Normalize the error so that adding it to the line of slope three
gives a strictly increasing curve with the same limiting slope. -/
theorem first_monotone_obstruction :
    ∃ f : ℕ → ℝ, f 0 = 0 ∧ (f =o[atTop] fun n => (n:ℝ)) ∧
      (∀ n : ℕ, |f (n+1) - f n| ≤ 1) ∧ StrictMono (fun n : ℕ => 3*(n:ℝ) + f n) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, |contrast f N 1| ≤ C) ∧ ¬ ScaleBound f := by
  obtain ⟨f,h₀,ho,⟨K,hK,hstep⟩,⟨C,hC,hc⟩,hbad⟩ := first_equal_obstruction
  let g (n : ℕ) := f n / (K+1)
  have hk : 0 < K+1 := by positivity
  have hg (n : ℕ) : |g (n+1) - g n| ≤ 1 := by
    unfold g
    rw [div_sub_div_same, abs_div, abs_of_pos hk, div_le_iff₀ hk, one_mul]
    linarith only [hstep n]
  refine ⟨g, by simp [g, h₀], ?_, hg, ?_, ⟨C/(K+1), by positivity, ?_⟩, ?_⟩
  · simpa only [g, div_eq_inv_mul] using ho.const_mul_left (K+1)⁻¹
  · apply strictMono_nat_of_lt_succ
    intro n
    push_cast
    linarith only [(abs_le.mp (hg n)).1]
  · intro N
    have he : contrast g N 1 = contrast f N 1 / (K+1) := by
      unfold contrast g
      ring
    rw [he, abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (hc N) hk.le
  · rintro ⟨D,hD,hd⟩
    apply hbad
    refine ⟨(K+1)*D, by positivity, fun n hn => ?_⟩
    have ht := hd n hn
    unfold g at ht
    rw [abs_div, abs_of_pos hk, div_le_iff₀' hk] at ht
    rw [mul_assoc]
    exact ht

end PrimeGeometry.Layers
