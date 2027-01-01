module

public import FirstWeights
public import VonKoch

/-!
# Recovering the error from one weighted neighbouring pair

At each iteration the arguments may get larger. Instead of inducting
on height, bound all heights at once, shrinking the coefficient of a
linear remainder by a factor of 59/60 at each step.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Filter Asymptotics

/-- Compare the two neighbouring increments with weights two and one.
The centre is n and the outer endpoints are the integer parts of 4n/5 and 4n/3. -/
noncomputable def firstTest (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  3*f n - 2*f (4*n/5) - f (4*n/3)

private theorem firstTest_bound (f : ℕ → ℝ) (h : ScaleBound f) :
    ScaleBound (firstTest f) := by
  obtain ⟨C,hC,hf⟩ := h
  apply (scaleBound_iff_isBigO _).mpr
  refine IsBigO.of_bound (6*C) ?_
  filter_upwards [first_weight_gap, eventually_ge_atTop (3 : ℕ)] with n hw hn
  change ‖firstTest f n‖ ≤ 6*C * ‖weight n‖
  have hw₀ := weight_pos (show 2 ≤ n by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw₀]
  have hb : ∀ k, 2 ≤ k → |f k| ≤ C * weight k := hf
  unfold firstTest
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hb n (by omega)),
    abs_le.mp (hb (4*n/5) (by omega)), abs_le.mp (hb (4*n/3) (by omega)),
    mul_le_mul_of_nonneg_left hw hC, mul_nonneg hC hw₀.le]

private theorem centre_bound (f : ℕ → ℝ) (n : ℕ) :
    3 * |f n| ≤ |firstTest f n| + 2 * |f (4*n/5)| + |f (4*n/3)| := by
  unfold firstTest
  rcases le_total 0 (f n) with h | h
  · rw [abs_of_nonneg h]
    linarith only [le_abs_self (3*f n - 2*f (4*n/5) - f (4*n/3)),
      le_abs_self (f (4*n/5)), le_abs_self (f (4*n/3))]
  · rw [abs_of_nonpos h]
    linarith only [neg_le_abs (3*f n - 2*f (4*n/5) - f (4*n/3)),
      neg_le_abs (f (4*n/5)), neg_le_abs (f (4*n/3))]

/-- Beyond a fixed finite prefix each iteration improves the linear
remainder. On the prefix the choice of D already suffices. -/
private theorem firstTest_inverse (f : ℕ → ℝ)
    (hlinear : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |f n| ≤ B * n)
    (h : ScaleBound (firstTest f)) : ScaleBound f := by
  obtain ⟨B,hB,hb⟩ := hlinear
  obtain ⟨C,hC,hc⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp first_weight_gap
  let ratio (n : ℕ) := |f n| / weight n
  obtain ⟨M,hM⟩ := ((Set.finite_Iic (N+3)).image ratio).bddAbove
  let D := max (100*C) M
  have hDC : 100*C ≤ D := le_max_left _ _
  have hD : 0 ≤ D := by linarith
  have step (t : ℕ) : ∀ n : ℕ, 2 ≤ n →
      |f n| ≤ D * weight n + (59/60 : ℝ)^t * B * n := by
    induction t with
    | zero =>
      intro n hn
      rw [pow_zero, one_mul]
      exact (hb n).trans (le_add_of_nonneg_left (mul_nonneg hD (weight_pos hn).le))
    | succ t ih =>
      intro n hn
      by_cases hp : n ≤ N+3
      · have hd : ratio n ≤ D :=
          (hM (Set.mem_image_of_mem ratio (Set.mem_Iic.mpr hp))).trans (le_max_right _ _)
        exact ((div_le_iff₀ (weight_pos hn)).mp hd).trans (le_add_of_nonneg_right (by positivity))
      have htest : |firstTest f n| ≤ C * weight n := hc n hn
      have hw := mul_le_mul_of_nonneg_left (hN n (by omega)) hD
      have hlin := mul_le_mul_of_nonneg_left (first_linear_gap n)
        (show 0 ≤ (59/60 : ℝ)^t * B by positivity)
      rw [pow_succ]
      linarith only [centre_bound f n, htest, hw, hlin,
        mul_le_mul_of_nonneg_right hDC (weight_pos hn).le,
        ih (4*n/5) (by omega), ih (4*n/3) (by omega)]
  refine ⟨D,hD,fun n hn => ?_⟩
  have hzero := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (59/60 : ℝ) by norm_num) (by norm_num)
  have hlim := ((hzero.mul_const B).mul_const (n:ℝ)).const_add (D * weight n)
  change |f n| ≤ D * weight n
  simpa only [zero_mul, add_zero] using
    ge_of_tendsto hlim (Eventually.of_forall (fun t => step t n hn))

/-- Under a linear growth bound, one weighted pair determines the
square-root log-squared estimate in both directions. -/
theorem firstTest_iff (f : ℕ → ℝ)
    (hlinear : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |f n| ≤ B * n) :
    ScaleBound (firstTest f) ↔ ScaleBound f :=
  ⟨firstTest_inverse f hlinear, firstTest_bound f⟩

end PrimeGeometry.Layers
