module

public import AltStair
public import AlternatingLinear
public import AlternatingRows
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cancellation on the rows with an odd integer quotient

These results are unconditional and use only Mathlib and the staircase
definition. The proof does not use a zero-free region or an RH estimate.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset

/-- Signed growth of the staircase over a single row. -/
noncomputable def rowChange (j : ℕ) : ℝ := stairError j - stairError (j-1)

/-- Union of the bands (n/2,n], (n/4,n/3], (n/6,n/5], ... -/
noncomputable def oddRows (n : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 n, if Odd (n/j) then rowChange j else 0

/-- The complementary bands are contained in the lower half. -/
noncomputable def evenRows (n : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 n, if Even (n/j) then rowChange j else 0

theorem oddRows_eq_alt (n : ℕ) : oddRows n = alt n stairError :=
  (alt_rows stairError stairError_zero n).symm

theorem stairError_split (n : ℕ) : stairError n = oddRows n + evenRows n := by
  rw [oddRows_eq_alt]
  exact alt_rows_complement stairError stairError_zero n

theorem evenRows_lower_half (n : ℕ) :
    evenRows n = ∑ j ∈ Ioc 0 (n/2), if Even (n/j) then rowChange j else 0 := by
  symm
  apply sum_subset
  · intro j hj
    simp only [mem_Ioc] at hj ⊢
    omega
  · intro j hj hl
    simp only [mem_Ioc] at hj hl
    have hu : n/j < 2 := (Nat.div_lt_iff_lt_mul hj.1).mpr (by omega)
    have hd := Nat.div_pos hj.2 hj.1
    simp [show n/j = 1 by omega]

/-- How many rows are covered, with an explicit error of order √n. -/
theorem oddRows_count {n : ℕ} (hn : 1 ≤ n) :
    |(((Ioc 0 n).filter (fun j => Odd (n/j))).card : ℝ) - n * log 2| ≤
      4 * ((n.sqrt : ℝ) + 1) := by
  have h := alt_linear_bound hn
  rw [alt_rows _ (by simp)] at h
  have he : (∑ j ∈ Ioc 0 n, if Odd (n/j) then (j : ℝ) - ↑(j-1 : ℕ) else 0) =
      (((Ioc 0 n).filter (fun j => Odd (n/j))).card : ℝ) := by
    rw [← sum_filter]
    refine (sum_congr rfl (g := fun _ => (1:ℝ)) ?_).trans (by simp)
    intro j hj
    have hl := (mem_Ioc.mp (mem_filter.mp hj).1).1
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    ring
  rwa [he] at h

/-- Explicit uncombined contributions from the two factorial sums,
the rounding and staircase correction, and the count of selected rows. -/
theorem oddRows_explicit {n : ℕ} (hn : 2 ≤ n) :
    |oddRows n| ≤ log ((n : ℝ)+1) + log (2*(n : ℝ)+1) +
      6 * (↑(2*n : ℕ).sqrt : ℝ) * log (2*(n : ℝ))^2 +
      12 * ((n.sqrt : ℝ)+1) := by
  have h₁ := abs_le.mp (alt_psi_bound n)
  have h₂ := abs_le.mp (alt_psi_bound (2*n))
  have h₃ := abs_le.mp (alt_bound_sqrt (n := 2*n) (f := quotientCorrection)
    (by positivity : (0 : ℝ) ≤ 3 * log (2*(n : ℝ))^2)
    (fun _ hj hle => quotientCorrection_bound hn hj hle))
  have h₄ := abs_le.mp (alt_linear_bound (by omega : 1 ≤ n))
  rw [oddRows_eq_alt, alt_stair_identity, abs_le]
  push_cast at h₂
  constructor <;> linarith

/-- Unconditional cancellation on all the odd-quotient bands.
The constant is deliberately loose to include n = 2. -/
theorem oddRows_bound {n : ℕ} (hn : 2 ≤ n) :
    |oddRows n| ≤ 100 * (√(n : ℝ) * log (n : ℝ)^2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (n.sqrt : ℝ) ≤ √(n : ℝ) := by
    apply (le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.sqrt_le' n
  have hs' : (↑(2*n : ℕ).sqrt : ℝ) ≤ 3/2 * √(n : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity)]
    have : (↑(2*n : ℕ).sqrt : ℝ)^2 ≤ 2*n := by exact_mod_cast Nat.sqrt_le' (2*n)
    linarith
  have h₁ : log ((n : ℝ)+1) ≤ 2*log (n : ℝ) := by
    have h := log_le_log (by positivity) (show (n : ℝ)+1 ≤ (n : ℝ)^2 by nlinarith)
    rw [log_pow, Nat.cast_ofNat] at h
    exact h
  have h₂ : log (2*(n : ℝ)+1) ≤ 3*log (n : ℝ) := by
    have h := log_le_log (by positivity) (show 2*(n : ℝ)+1 ≤ (n : ℝ)^3 by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg (n : ℝ))])
    rw [log_pow, Nat.cast_ofNat] at h
    exact h
  have h₃ : log (2*(n : ℝ)) ≤ 2 * log (n : ℝ) := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_le_log (by norm_num) hn']
  have ht : 2/3 ≤ log (n : ℝ) := by linarith [log_two_gt_d9, log_le_log (by norm_num) hn']
  have hu : 1 ≤ √(n : ℝ) := one_le_sqrt.mpr (by linarith)
  have hlog : log (n : ℝ) ≤ 3/2 * log (n : ℝ)^2 := by nlinarith
  have hlb : 4/9 ≤ log (n : ℝ)^2 := by nlinarith
  have hd := mul_le_mul hs' (pow_le_pow_left₀ (log_nonneg (by linarith)) h₃ 2)
    (sq_nonneg _) (by positivity)
  linarith only [oddRows_explicit hn, h₁, h₂, hs, hu, hd, hlog, hlb,
    mul_le_mul_of_nonneg_left hlb (sqrt_nonneg (n : ℝ)),
    mul_le_mul_of_nonneg_right hu (sq_nonneg (log (n : ℝ)))]

/-- At a square endpoint, the accumulated strip sum differs from the
even-quotient contribution by a controlled error and a fixed initial value. -/
theorem strips_minus_evenRows {m : ℕ} (hm : 3 ≤ m) :
    |(∑ i ∈ Ico 3 m, stripChange i) + stairError 9 - evenRows (m^2)| ≤
      400 * (m * log (m : ℝ)^2) := by
  have h := oddRows_bound (by nlinarith : 2 ≤ m^2)
  rw [Nat.cast_pow, sqrt_sq (by positivity), log_pow, Nat.cast_ofNat] at h
  rw [sum_stripChange hm, show (3:ℕ)^2 = 9 by decide, sub_add_cancel,
    stairError_split, add_sub_cancel_right]
  linarith

end PrimeGeometry.Layers
