module

public import OverlapCriterion
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The overlap window at square height

The first m rows cost only O(m), even with absolute values. After
discarding these rows at height m², the remaining quotients lie between
12 and m − 1. The signed estimate on this window is equivalent to RH.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real

/-- The overlapping rows above the square root of the height. -/
noncomputable def overlapWindow (m : ℕ) : ℝ :=
  ∑ j ∈ Ioc m (m^2/12), (deepMask (m^2/j) : ℝ) * (thetaError j - thetaError (j-1))

theorem overlap_window_quotient {m j : ℕ} (hj : j ∈ Ioc m (m^2/12)) :
    12 ≤ m^2/j ∧ m^2/j < m := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
  have hp : 0 < j := by omega
  have hm : 0 < m := Nat.pos_of_ne_zero fun he => by simp [he] at hl hu; omega
  rw [Nat.le_div_iff_mul_le hp, Nat.div_lt_iff_lt_mul hp, Nat.mul_comm 12 j]
  exact ⟨(Nat.le_div_iff_mul_le (by decide : 0 < 12)).mp hu,
    by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hl hm⟩

/-- Absolute cost of any prefix of centred prime rows with bounded weights. -/
theorem overlap_prefix (w : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ j, |w j| ≤ B) (k : ℕ) :
    ∑ j ∈ Ioc 0 k, |w j * (thetaError j - thetaError (j-1))| ≤
      B * (Chebyshev.theta k + k) := by
  induction k with
  | zero => simp [Chebyshev.theta_zero]
  | succ k ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le k), Nat.add_sub_cancel, abs_mul]
    have hm : Chebyshev.theta k ≤ Chebyshev.theta (↑(k+1 : ℕ)) :=
      Chebyshev.theta_mono (by exact_mod_cast Nat.le_succ k)
    have hd : |thetaError (k+1) - thetaError k| ≤
        Chebyshev.theta (↑(k+1 : ℕ)) - Chebyshev.theta k + 1 := by
      rw [abs_le]
      unfold thetaError
      push_cast at hm ⊢
      constructor <;> linarith
    refine (add_le_add ih (mul_le_mul (hw _) hd (abs_nonneg _) hB)).trans ?_
    push_cast
    exact le_of_eq (by ring)

/-- For bounded weights the discarded rows cost at most a constant
times the square root of the height, times the weight bound. -/
theorem drop_bottom_rows (w : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ j, |w j| ≤ B) (m u : ℕ) :
    |(∑ j ∈ Ioc 0 u, w j * (thetaError j - thetaError (j-1))) -
      ∑ j ∈ Ioc m u, w j * (thetaError j - thetaError (j-1))| ≤
        B * (log 4 + 1) * m := by
  let k := min m u
  have hkm : k ≤ m := min_le_left _ _
  have hku : k ≤ u := min_le_right _ _
  have he : Ioc k u = Ioc m u := by
    ext j
    simp only [mem_Ioc, k]
    omega
  rw [← sum_Ioc_consecutive _ (Nat.zero_le k) hku, he, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ((overlap_prefix w hB hw k).trans ?_)
  have hl : (k:ℝ) ≤ m := by exact_mod_cast hkm
  have ht := (Chebyshev.theta_mono hl).trans
    (Chebyshev.theta_le_log4_mul_x (by positivity))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hl, ht]) hB

/-- Dropping the first m rows costs at most a linear term in m. -/
theorem overlap_window_error (m : ℕ) :
    |overlapTail thetaError (m^2) - overlapWindow m| ≤ 6 * (log 4 + 1) * m := by
  apply drop_bottom_rows (fun j => (deepMask (m^2/j) : ℝ)) (by norm_num)
  intro j
  exact_mod_cast deepMask_bound (m^2/j)

/-- Only rows in the window (m, m²/12] are needed for the signed test. -/
theorem overlap_window_iff_RH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
      |overlapWindow m| ≤ C * (m * log (m:ℝ)^2)) ↔ RiemannHypothesis := by
  rw [← overlap_iff_RH]
  have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hd (m : ℕ) (hm : 2 ≤ m) :
      |overlapTail thetaError (m^2) - overlapWindow m| ≤
        24 * (log 4 + 1) * (m * log (m:ℝ)^2) := by
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hl : 1/2 ≤ log (m:ℝ) := by linarith [log_two_gt_d9, log_le_log (by norm_num) hm']
    have hs : 1/4 ≤ log (m:ℝ)^2 := by nlinarith
    refine (overlap_window_error m).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (log 4 + 1) * m)]
  constructor <;> rintro ⟨C,hC,h⟩ <;>
    refine ⟨C + 24 * (log 4 + 1), by positivity, fun m hm => ?_⟩ <;>
    rw [abs_le] <;> constructor <;>
    linarith only [abs_le.mp (hd m hm), abs_le.mp (h m hm)]

end PrimeGeometry.Layers
