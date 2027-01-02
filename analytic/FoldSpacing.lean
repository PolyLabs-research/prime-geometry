module

public import FoldMultiple

/-!
# Corrections supported on odd multiples only

The count of odd multiples of d is the count of multiples of d
minus the count of multiples of 2d. Its prime-power sum is therefore
a difference of two complete log factorials.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset
open ArithmeticFunction (vonMangoldt)

noncomputable def foldStep (d t : ℕ) : ℝ :=
  (↑(t/d) : ℝ) - (↑(t/(2*d)):ℝ)

noncomputable def foldLog (n d : ℕ) : ℝ :=
  log (((n/d).factorial : ℕ) : ℝ) - log (((n/(2*d)).factorial : ℕ) : ℝ)

theorem fold_step_bound (d t : ℕ) (hd : 1 ≤ d) :
    |foldStep d t - (t:ℝ)/(2*d)| ≤ 2 := by
  have ha := row_floor t d hd
  have hb := row_floor t (2*d) (by omega)
  push_cast at hb
  have he : (t:ℝ)/d = 2*((t:ℝ)/(2*d)) := by field_simp
  rw [he] at ha
  unfold foldStep
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith only [ha,hb]

theorem fold_step_exact (n J d : ℕ) (hd : 1 ≤ d) (hj : n/d ≤ J) :
    (∑ j ∈ Ioc 0 J, vonMangoldt j * foldStep d (n/j)) = foldLog n d := by
  simp only [foldLog,foldStep,mul_sub,sum_sub_distrib]
  rw [row_factorial _ _ _ hj, row_factorial _ _ _
    ((Nat.div_le_div_left (show d ≤ 2*d by omega) hd).trans hj)]

theorem fold_log_bound (n d : ℕ) (hd : 1 ≤ d) (hn : 2*d ≤ n) :
    |foldLog n d - (n:ℝ)/(2*d) * (log (2*(n:ℝ)/d) - 1)| ≤ 8 + 2*log (n:ℝ) := by
  have hp : 1 ≤ n := by omega
  have he : (n:ℝ)/(2*d) * (log (2*(n:ℝ)/d) - 1) =
      (n:ℝ)/d * (log ((n:ℝ)/d) - 1) -
      (n:ℝ)/(2*d) * (log ((n:ℝ)/(2*d)) - 1) := by
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    field_simp
    ring
  have h₁ := row_factorial_bound n d hd (by omega)
  have h₂ := row_factorial_bound n (2*d) (by omega) hn
  push_cast at h₂
  rw [he,foldLog]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

noncomputable def foldA (H : ℕ) (s z : ℝ) := H * (s + z / log 3)
noncomputable def foldB (H : ℕ) (z : ℝ) := -(3*(H:ℝ)) * (z / log 3)

theorem fold_coefficients (H : ℕ) (s z : ℝ) (hs : |s| ≤ 6) (hz : |z| ≤ 30) :
    |foldA H s z| + |foldB H z| ≤ 246 * H := by
  have hl : 1/2 < log 3 := by
    linarith [log_two_gt_d9,log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 3)]
  have h : |z / log 3| ≤ 60 := by
    rw [abs_div,abs_of_pos (by linarith : 0 < log 3), div_le_iff₀ (by linarith)]
    linarith
  have ha := (abs_add_le s (z / log 3)).trans (add_le_add hs h)
  rw [foldA,foldB,abs_mul,abs_mul,abs_neg,Nat.abs_cast,
    abs_of_nonneg (by positivity : 0 ≤ 3*(H:ℝ))]
  linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) H),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) H)]

theorem fold_linear_cancel (H : ℕ) (x s z : ℝ) (hh : 1 ≤ H) :
    foldA H s z * (x/(2*H)) + foldB H z * (x/(2*(3*H))) = x/2 * s := by
  unfold foldA foldB
  have hl : 0 < log 3 := log_pos (by norm_num)
  field_simp
  ring

theorem fold_log_cancel (H : ℕ) (x s z : ℝ) (hh : 1 ≤ H) (hx : 0 < x) :
    foldA H s z * (x/(2*H) * (log (2*x/H) - 1)) +
    foldB H z * (x/(2*(3*H)) * (log (2*x/(3*H)) - 1)) =
      x/2 * (s * (log (2*x/H) - 1) + z) := by
  have hl : 0 < log 3 := log_pos (by norm_num)
  rw [show 2*x/(3*H) = 2*x/H/3 by rw [mul_comm (3:ℝ), div_mul_eq_div_div],
    log_div (by positivity : 2*x/H ≠ 0) (by norm_num : (3:ℝ) ≠ 0)]
  unfold foldA foldB
  field_simp
  ring

end PrimeGeometry.Layers
