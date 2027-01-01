module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A simultaneous phase for the three terms of an equal-weight comparison

Use the angles of the triangle with sides A, B and 2. After seven and
nine revolutions respectively, the two phase requirements agree for
some real exponent strictly between one half and one.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real

noncomputable def firstAngle (A B : ℝ) := arccos ((4 + A^2 - B^2) / (4*A))

noncomputable def firstPhase (s : ℝ) : ℝ :=
  (14*π - firstAngle ((4/5:ℝ)^s) ((4/3:ℝ)^s)) * log (4/3) -
  (18*π - firstAngle ((4/3:ℝ)^s) ((4/5:ℝ)^s)) * log (5/4)

private theorem log_four_thirds :
    0.28768207 ≤ log (4/3) ∧ log (4/3) ≤ 0.28768208 := by
  rw [log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2^2 by norm_num, log_pow]
  norm_num
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9, log_three_gt_d9, log_three_lt_d9]

private theorem log_five_fourths :
    0.22314355 ≤ log (5/4) ∧ log (5/4) ≤ 0.22314356 := by
  rw [log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2^2 by norm_num, log_pow]
  norm_num
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9, log_five_gt_d9, log_five_lt_d9]

private theorem angle_upper {A B x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : 1 - x^2/2 + x^4*(5/96) ≤ (4 + A^2 - B^2)/(4*A)) :
    firstAngle A B ≤ x := by
  have hc := (abs_le.mp (cos_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx]))).2
  rw [abs_of_nonneg hx] at hc
  have he : cos x ≤ (4 + A^2 - B^2)/(4*A) := by linarith
  exact (arccos_le_arccos he).trans_eq (arccos_cos hx (by linarith [pi_gt_d2]))

private theorem angle_lower {A B x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : (4 + A^2 - B^2)/(4*A) ≤ 1 - x^2/2 - x^4*(5/96)) :
    x ≤ firstAngle A B := by
  have hc := (abs_le.mp (cos_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx]))).1
  rw [abs_of_nonneg hx] at hc
  have he : (4 + A^2 - B^2)/(4*A) ≤ cos x := by linarith
  exact (arccos_cos hx (by linarith [pi_gt_d2])).symm.trans_le (arccos_le_arccos he)

theorem firstPhase_half : 0 < firstPhase (1/2) := by
  have ha : firstAngle (√(4/5)) (√(4/3)) ≤ 0.255 := by
    apply angle_upper (by norm_num) (by norm_num)
    rw [sq_sqrt (by norm_num), sq_sqrt (by norm_num), le_div_iff₀ (by positivity)]
    have h : √(4/5) ≤ 0.895 := sqrt_le_iff.mpr (by norm_num)
    linarith only [h]
  have hb : 0.19 ≤ firstAngle (√(4/3)) (√(4/5)) := by
    apply angle_lower (by norm_num) (by norm_num)
    rw [sq_sqrt (by norm_num), sq_sqrt (by norm_num), div_le_iff₀ (by positivity)]
    have h : 1.1546 ≤ √(4/3) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [h]
  unfold firstPhase
  rw [← sqrt_eq_rpow, ← sqrt_eq_rpow, sub_pos]
  have hu : 14 * 3.141592 - 0.255 ≤ 14*π - firstAngle (√(4/5)) (√(4/3)) :=
    by linarith [pi_gt_d6]
  have hv : 18*π - firstAngle (√(4/3)) (√(4/5)) ≤ 18 * 3.141593 - 0.19 :=
    by linarith [pi_lt_d6]
  refine lt_of_le_of_lt (mul_le_mul hv log_five_fourths.2 (by linarith [log_five_fourths.1])
    (by norm_num)) ?_
  exact lt_of_lt_of_le (by norm_num)
    (mul_le_mul hu log_four_thirds.1 (by norm_num) (by linarith))

theorem firstPhase_one : firstPhase 1 < 0 := by
  have ha : 0.45 ≤ firstAngle (4/5) (4/3) :=
    angle_lower (by norm_num) (by norm_num) (by norm_num)
  have hb : firstAngle (4/3) (4/5) ≤ 0.28 :=
    angle_upper (by norm_num) (by norm_num) (by norm_num)
  unfold firstPhase
  rw [rpow_one, rpow_one, sub_neg]
  have hu : 14*π - firstAngle (4/5) (4/3) ≤ 14 * 3.141593 - 0.45 :=
    by linarith [pi_lt_d6]
  have hv : 18 * 3.141592 - 0.28 ≤ 18*π - firstAngle (4/3) (4/5) :=
    by linarith [pi_gt_d6]
  refine lt_of_le_of_lt (mul_le_mul hu log_four_thirds.2 (by linarith [log_four_thirds.1])
    (by norm_num)) ?_
  exact lt_of_lt_of_le (by norm_num)
    (mul_le_mul hv log_five_fourths.1 (by norm_num) (by linarith))

theorem firstPhase_zero : ∃ s : ℝ, 1/2 < s ∧ s < 1 ∧ firstPhase s = 0 := by
  have hc : Continuous firstPhase := by
    unfold firstPhase firstAngle
    fun_prop (disch := intros; positivity)
  obtain ⟨s,hs,he⟩ := intermediate_value_Ioo' (show (1/2:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show 0 ∈ Set.Ioo (firstPhase 1) (firstPhase (1/2)) from
      ⟨firstPhase_one, firstPhase_half⟩)
  exact ⟨s,hs.1,hs.2,he⟩

end PrimeGeometry.Layers
