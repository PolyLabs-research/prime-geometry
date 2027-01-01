module

public import FirstAngles

/-!
# An oscillation undetected by the equal-weight comparison

The complex powers of 4/5 and 4/3 are the two sides of a triangle
with base 2. The zero of firstPhase supplies the same frequency for
both rotations, with opposite vertical components.
-/

public section

namespace PrimeGeometry.Layers

open Real

private theorem angle_projection {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (ha' : A ≤ 2) (hb' : B ≤ 2) (hs : 2 ≤ A+B) :
    A * cos (firstAngle A B) = (4+A^2-B^2)/4 := by
  have h₀ : -1 ≤ (4 + A^2 - B^2) / (4*A) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h₁ : (4 + A^2 - B^2) / (4*A) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_le_sq₀ (show 0 ≤ 2-A by linarith) hb.le |>.mpr (by linarith)]
  rw [firstAngle, cos_arccos h₀ h₁]
  field_simp

private theorem angle_balance {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (ha' : A ≤ 2) (hb' : B ≤ 2) (hs : 2 ≤ A+B) :
    A * cos (firstAngle A B) + B * cos (firstAngle B A) = 2 ∧
    A * sin (firstAngle A B) = B * sin (firstAngle B A) := by
  have h₁ := angle_projection ha hb ha' hb' hs
  have h₂ := angle_projection hb ha hb' ha' (by linarith)
  refine ⟨by linarith, ?_⟩
  have hn (x y : ℝ) : 0 ≤ sin (firstAngle x y) := by
    rw [firstAngle, sin_arccos]
    positivity
  apply (sq_eq_sq₀ (mul_nonneg ha.le (hn _ _)) (mul_nonneg hb.le (hn _ _))).mp
  calc
    _ = A^2 - (A*cos (firstAngle A B))^2 := by rw [mul_pow, sin_sq, mul_pow]; ring
    _ = B^2 - (B*cos (firstAngle B A))^2 := by rw [h₁,h₂]; ring
    _ = _ := by rw [mul_pow, mul_pow, sin_sq]; ring

private theorem exponents_balance {s : ℝ} (hs : 1/2 < s) (hu : s < 1) :
    let A := (4/5:ℝ)^s
    let B := (4/3:ℝ)^s
    A * cos (firstAngle A B) + B * cos (firstAngle B A) = 2 ∧
    A * sin (firstAngle A B) = B * sin (firstAngle B A) := by
  have hs₀ : 0 ≤ s := by linarith
  have ha : (4/5:ℝ)^s ≤ 1 := rpow_le_one (by norm_num) (by norm_num) hs₀
  have hb := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4/3 by norm_num) hu.le
  rw [rpow_one] at hb
  have hp : 1 ≤ (4/5:ℝ)^s * (4/3:ℝ)^s := by
    rw [← mul_rpow (by norm_num) (by norm_num)]
    exact one_le_rpow (by norm_num) hs₀
  apply angle_balance (by positivity) (by positivity) (by linarith) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr ha)
    (sub_nonneg.mpr (one_le_rpow (show (1:ℝ) ≤ 4/3 by norm_num) hs₀))]

private theorem real_cpow_parts {x : ℝ} (hx : 0 < x) (s t : ℝ) :
    ((x:ℂ) ^ (⟨s,t⟩ : ℂ)).re = x^s * cos (log x*t) ∧
    ((x:ℂ) ^ (⟨s,t⟩ : ℂ)).im = x^s * sin (log x*t) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le,
    Complex.exp_re, Complex.exp_im, rpow_def_of_pos hx]
  simp

/-- A root strictly inside the strip, established by inequalities and continuity. -/
theorem first_complex_root : ∃ z : ℂ, 1/2 < z.re ∧ z.re < 1 ∧
    ((4/5:ℝ):ℂ)^z + ((4/3:ℝ):ℂ)^z = 2 := by
  obtain ⟨s,hs,hu,hp⟩ := firstPhase_zero
  let A := (4/5:ℝ)^s
  let B := (4/3:ℝ)^s
  let t := (14*π - firstAngle A B) / log (5/4)
  have hlog : 0 < log (5/4) := log_pos (by norm_num)
  have h₁ : log (4/5)*t = firstAngle A B - (7:ℕ) * (2*π) := by
    rw [show (4/5:ℝ) = (5/4:ℝ)⁻¹ by norm_num, log_inv]
    unfold t
    field_simp
    ring
  have h₂ : log (4/3)*t = -(firstAngle B A - (9:ℕ) * (2*π)) := by
    change (14*π - firstAngle A B) * log (4/3) - (18*π - firstAngle B A) * log (5/4) = 0 at hp
    unfold t
    rw [← mul_div_assoc, div_eq_iff hlog.ne']
    push_cast
    linarith
  obtain ⟨hcos,hsin⟩ := exponents_balance hs hu
  obtain ⟨hr₁,hi₁⟩ := real_cpow_parts (show (0:ℝ) < 4/5 by norm_num) s t
  obtain ⟨hr₂,hi₂⟩ := real_cpow_parts (show (0:ℝ) < 4/3 by norm_num) s t
  refine ⟨⟨s,t⟩, hs, hu, ?_⟩
  apply Complex.ext
  · rw [Complex.add_re, hr₁, hr₂, h₁, h₂, cos_neg, cos_sub_nat_mul_two_pi,
      cos_sub_nat_mul_two_pi, Complex.re_ofNat]
    exact hcos
  · rw [Complex.add_im, hi₁, hi₂, h₁, h₂, sin_neg, sin_sub_nat_mul_two_pi,
      sin_sub_nat_mul_two_pi, Complex.im_ofNat, mul_neg, ← sub_eq_add_neg]
    exact sub_eq_zero.mpr hsin

end PrimeGeometry.Layers
