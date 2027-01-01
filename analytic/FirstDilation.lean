module

public import FirstPair
public import FirstAltTheta
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cancellation of the first comparison across reciprocal scales

The alternating transform commutes exactly with the three floor maps.
Thus the prime estimates apply to the first comparison with either
choice of weights, without an assumption on zeta zeros.
-/

public section

namespace PrimeGeometry.Layers

open Real Finset

theorem alt_div (f : ℕ → ℝ) (hf : f 0 = 0) (n k : ℕ) :
    alt n (fun j => f (j/k)) = alt (n/k) f := by
  have hd (i : ℕ) : n/(i+1)/k = n/k/(i+1) := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm k]
  simp only [alt_eq, hd]
  symm
  refine sum_subset (range_mono (Nat.div_le_self _ _)) ?_
  intro i _ hi
  have := not_lt.mp (mt mem_range.mpr hi)
  rw [Nat.div_eq_of_lt (by omega : n/k < i+1), hf, mul_zero]

theorem alt_tilted (f : ℕ → ℝ) (hf : f 0 = 0) (n : ℕ) :
    alt n (tilted f) = tilted (fun j => alt j f) n := by
  unfold tilted
  rw [alt_sub, alt_sub, alt_const_mul, alt_const_mul]
  simp only [alt_div f hf]

theorem alt_first (f : ℕ → ℝ) (hf : f 0 = 0) (n : ℕ) :
    alt n (fun j => contrast f j 1) = contrast (fun j => alt j f) n 1 := by
  unfold contrast
  rw [alt_sub, alt_sub, alt_const_mul]
  simp only [alt_div f hf]

private theorem both_estimates {f : ℕ → ℝ} (hf : f 0 = 0) (n : ℕ) {B : ℝ}
    (hb : ∀ k ≤ n, |alt k f| ≤ B) :
    |alt n (fun j => contrast f j 1)| ≤ 4*B ∧ |alt n (tilted f)| ≤ 6*B := by
  rw [alt_first f hf, alt_tilted f hf]
  unfold contrast tilted
  norm_num only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [abs_le.mp (hb _ (Nat.div_le_self n 3)),
      abs_le.mp (hb _ (Nat.div_le_self n 4)), abs_le.mp (hb _ (Nat.div_le_self n 5))]

/-- For the single prime sum the alternating total costs only a square root. -/
theorem first_theta_cancellation : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    |alt n (fun j => contrast thetaError j 1)| ≤ C * (√(n:ℝ) + 1) ∧
    |alt n (tilted thetaError)| ≤ C * (√(n:ℝ) + 1) := by
  obtain ⟨C,hC,h⟩ := alt_theta_error
  have hz : thetaError 0 = 0 := by simp [thetaError, Chebyshev.theta_zero]
  refine ⟨6*C, by positivity, fun n => ?_⟩
  have hb (k : ℕ) (hk : k ≤ n) : |alt k thetaError| ≤ C * (√(n:ℝ) + 1) :=
    (h k).trans (by gcongr)
  obtain ⟨ha,ht⟩ := both_estimates hz n hb
  constructor <;> linarith only [ha, ht, show 0 ≤ C * (√(n:ℝ)+1) by positivity]

private noncomputable def missed (j : ℕ) := thetaError j - thetaError (2*(j/2))

private theorem alt_double_theta (n : ℕ) :
    alt n primeError = alt n thetaError + alt (2*n) thetaError - alt (2*n) missed := by
  have h₀ : (fun j => thetaError (2*j)) 0 = 0 := by simp [thetaError, Chebyshev.theta_zero]
  have hh := alt_half n (fun j => thetaError (2*j)) h₀
  have he : primeError = fun j => thetaError j + thetaError (2*j) := funext primeError_eq
  rw [he]
  unfold missed
  rw [alt_sub, hh]
  simp only [alt, sum_add_distrib]
  ring

private theorem alt_missed (n : ℕ) :
    |alt n missed| ≤ 2 * (n.sqrt:ℝ) * (log (n:ℝ)+1) := by
  refine alt_bound_sqrt (by positivity) ?_
  intro j hj hle
  unfold missed
  rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with he|he
  · rw [← he, sub_self, abs_zero]
    positivity
  generalize j/2 = i at he ⊢
  rw [he]
  refine (theta_step _).trans (add_le_add_left ?_ _)
  apply log_le_log (by positivity)
  exact_mod_cast (show 2*i+1 ≤ n by omega)

/-- At square height, the original two-scale prime comparison cancels at
the proposed m log m scale when alternated over all quotient heights. -/
theorem first_prime_cancellation : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
    |alt (m^2) (fun j => primePair j 1)| ≤ C * (m * log (m:ℝ)) ∧
    |alt (m^2) (tilted primeError)| ≤ C * (m * log (m:ℝ)) := by
  obtain ⟨C,hC,h⟩ := alt_theta_error
  have hz : primeError 0 = 0 := by simp [primeError, Chebyshev.theta_zero]
  refine ⟨6*(12*C+24), by positivity, fun m hm => ?_⟩
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hl : 1/2 ≤ log (m:ℝ) := by linarith [log_two_gt_d9, log_le_log (by norm_num) hm']
  have hb (k : ℕ) (hk : k ≤ m^2) :
      |alt k primeError| ≤ (12*C+24) * (m * log (m:ℝ)) := by
    have hs : √(↑(2*k : ℕ):ℝ) ≤ 2*(m:ℝ) := by
      rw [sqrt_le_iff]
      exact ⟨by positivity, by exact_mod_cast (show 2*k ≤ (2*m)^2 by nlinarith)⟩
    have hs₁ := (sqrt_le_sqrt (Nat.cast_le.mpr (show k ≤ 2*k by omega))).trans hs
    have hi : (↑(2*k : ℕ).sqrt : ℝ) ≤ 2*(m:ℝ) :=
      le_trans ((le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' (2*k))) hs
    have hp : log (↑(2*k : ℕ):ℝ)+1 ≤ 6*log (m:ℝ) := by
      by_cases hk₀ : k = 0
      · simp only [hk₀, mul_zero, Nat.cast_zero, log_zero]
        linarith
      have hj := log_le_log (show 0 < (k:ℝ) by positivity) (Nat.cast_le.mpr hk)
      rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at hj
      rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)]
      linarith [log_two_lt_d9]
    have h₁ := (h k).trans (mul_le_mul_of_nonneg_left
      (show √(k:ℝ)+1 ≤ 3*m by linarith) hC)
    have h₂ := (h (2*k)).trans (mul_le_mul_of_nonneg_left
      (show √(↑(2*k : ℕ):ℝ)+1 ≤ 3*m by linarith) hC)
    have h₃ := (alt_missed (2*k)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ 2 by norm_num)) hp (by positivity) (by positivity))
    rw [alt_double_theta, abs_le]
    constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp h₃,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ C * m by positivity)]
  obtain ⟨ha,ht⟩ := both_estimates hz (m^2) hb
  unfold primePair
  constructor <;> linarith only [ha, ht, show 0 ≤ (12*C+24) * (m * log (m:ℝ)) by positivity]

end PrimeGeometry.Layers
