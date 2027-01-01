module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Recovering an error term from its values at two scales

A bound for `f n + f (2*n)` alone only controls the even indices in terms
of smaller ones. A logarithmic bound on each jump closes the odd gaps.
-/

@[expose] public section

namespace PrimeGeometry

open Real

/-- The square-root times log-squared scale on integers starting at two. -/
def ScaleBound (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    |f n| ≤ C * (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2)

noncomputable def weight (n : ℕ) : ℝ := √(n : ℝ) * (log (n : ℝ)) ^ 2

lemma weight_pos {n : ℕ} (hn : 2 ≤ n) : 0 < weight n := by
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have := log_pos h
  unfold weight
  positivity

lemma weight_double {m : ℕ} (hm : 2 ≤ m) : weight (2*m) ≤ 8 * weight m := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm' : 0 < (m : ℝ) := by linarith
  have hs : √(2 * (m : ℝ)) ≤ 2 * √(m : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity), mul_pow, sq_sqrt hm'.le]
    linarith
  have hl : log (2 * (m : ℝ)) ≤ 2 * log (m : ℝ) := by
    rw [log_mul (by norm_num) hm'.ne']
    linarith [log_le_log (by norm_num) h]
  have h0 : 0 ≤ log (2 * (m : ℝ)) := log_nonneg (by linarith)
  unfold weight
  push_cast
  calc
    _ ≤ 2 * √(m : ℝ) * (2 * log (m : ℝ)) ^ 2 := by gcongr
    _ = _ := by ring

private lemma weight_half {m n : ℕ} (hm : 2 ≤ m) (hmn : 2*m ≤ n) :
    weight m ≤ (3 / 4) * weight n := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h' : 2 * (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hs : √(m : ℝ) ≤ 3 / 4 * √(n : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity), mul_pow, sq_sqrt (by positivity)]
    linarith
  have hl : log (m : ℝ) ≤ log (n : ℝ) := log_le_log (by linarith) (by linarith)
  have h0 : 0 ≤ log (m : ℝ) := log_nonneg (by linarith)
  unfold weight
  rw [← mul_assoc]
  gcongr

private lemma weight_jump {n : ℕ} (hn : 2 ≤ n) :
    log (n : ℝ) + 1 ≤ 6 * weight n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 / 2 ≤ log (n : ℝ) := by linarith [log_two_gt_d9, log_le_log (by norm_num) h]
  have hs : 1 ≤ √(n : ℝ) := one_le_sqrt.mpr (by linarith)
  calc
    _ ≤ 6 * (log (n : ℝ)) ^ 2 := by nlinarith
    _ ≤ 6 * weight n := by
      unfold weight
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hs) (by norm_num)

/-- Halving absorbs three quarters of the error allowance. The remaining
quarter covers the two-scale estimate and one possible odd-index jump. -/
theorem dyadic_iff (f : ℕ → ℝ)
    (hstep : ∀ n : ℕ, 2 ≤ n → |f (n+1) - f n| ≤ log ((n : ℝ)+1) + 1) :
    ScaleBound (fun n => f n + f (2*n)) ↔ ScaleBound f := by
  constructor
  · rintro ⟨C, hC, hsum⟩
    let D := max (4 * (C + 6)) (max (|f 2| / weight 2) (|f 3| / weight 3))
    have hD : 4 * (C + 6) ≤ D := le_max_left _ _
    have hD0 : 0 ≤ D := by linarith
    refine ⟨D, hD0, ?_⟩
    intro n
    change 2 ≤ n → |f n| ≤ D * weight n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn4 : n < 4
      · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
        · exact (div_le_iff₀ (weight_pos (by decide : 2 ≤ 2))).mp
            ((le_max_left _ _).trans (le_max_right _ _))
        · exact (div_le_iff₀ (weight_pos (by decide : 2 ≤ 3))).mp
            ((le_max_right _ _).trans (le_max_right _ _))
      let m := n / 2
      have hm : 2 ≤ m := by unfold m; omega
      have hmn : 2*m ≤ n := by unfold m; omega
      have hw := weight_half hm hmn
      have hw0 := (weight_pos hn).le
      have hj : |f n - f (2*m)| ≤ 6 * weight n := by
        rcases (show n = 2*m ∨ n = 2*m+1 by unfold m; omega) with h | h
        · rw [← h, sub_self, abs_zero]
          positivity
        · refine (le_trans ?_ (weight_jump hn))
          rw [h, Nat.cast_add, Nat.cast_one]
          exact hstep (2*m) (by omega)
      have hi := ih m (by omega) hm
      have ht : |f m + f (2*m)| ≤ C * weight m := hsum m hm
      calc
        |f n| = |(f n - f (2*m)) + ((f m + f (2*m)) - f m)| := by ring_nf
        _ ≤ |f n - f (2*m)| + (|f m + f (2*m)| + |f m|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
        _ ≤ 6 * weight n + (C * weight m + D * weight m) :=
          add_le_add hj (add_le_add ht hi)
        _ ≤ D * weight n := by
          linarith only [mul_le_mul_of_nonneg_left hw hD0, mul_le_mul_of_nonneg_left hw hC,
            mul_le_mul_of_nonneg_right hD hw0, mul_nonneg hC hw0]
  · rintro ⟨C, hC, hf⟩
    refine ⟨9*C, by positivity, fun n hn => ?_⟩
    calc
      |f n + f (2*n)| ≤ |f n| + |f (2*n)| := abs_add_le _ _
      _ ≤ C * weight n + C * weight (2*n) := add_le_add (hf n hn) (hf (2*n) (by omega))
      _ ≤ 9 * C * weight n := by
        linarith only [mul_le_mul_of_nonneg_left (weight_double hn) hC]

/-- Each jump of the centred Chebyshev function is Λ(n+1) − 1. -/
theorem psi_error_step (n : ℕ) :
    |(Chebyshev.psi (↑(n+1 : ℕ)) - ↑(n+1 : ℕ)) - (Chebyshev.psi ↑n - ↑n)| ≤
      log ((n : ℝ)+1) + 1 := by
  have h := ArithmeticFunction.vonMangoldt_le_log (n := n+1)
  have h0 := ArithmeticFunction.vonMangoldt_nonneg (n := n+1)
  simp only [Chebyshev.psi, Nat.floor_natCast, Finset.sum_Ioc_succ_top (Nat.zero_le n)]
  push_cast at h ⊢
  rw [abs_le]
  constructor <;> linarith

/-- The two-scale estimate suffices to recover the full Chebyshev estimate. -/
theorem psi_dyadic_iff :
    ScaleBound (fun n => (Chebyshev.psi n - n) + (Chebyshev.psi ↑(2*n : ℕ) - ↑(2*n : ℕ))) ↔
      ScaleBound (fun n => Chebyshev.psi n - n) :=
  dyadic_iff (fun n => Chebyshev.psi n - n) (fun n _ => psi_error_step n)

end PrimeGeometry
