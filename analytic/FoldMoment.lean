module

public import RowStrip

/-!
# Two moments on odd columns

A complete family of odd multiples of an odd divisor d is the difference
of the complete families at d and 2d. This gives the odd prefix its own
slope and logarithmic moment, with the same order of rounding error.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def foldSlope (D : ℕ) : ℝ :=
  ∑ d ∈ (Ioc 0 D).filter (fun d => ¬ 2 ∣ d), (μ d : ℝ)/d

noncomputable def foldMoment (D : ℕ) : ℝ :=
  (∑ d ∈ (Ioc 0 D).filter (fun d => ¬ 2 ∣ d), (μ d : ℝ)/d * log (((D:ℝ)*2+1)/d)) - 2

noncomputable def foldPrefix (D t : ℕ) : ℝ :=
  ∑ k ∈ (Ioc D t).filter (fun k => ¬ 2 ∣ k), directCoeff D k

private theorem fold_even_sum (n d : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ (Ioc 0 (n/d)).filter (fun j => 2 ∣ j), f (d*j)) =
      ∑ j ∈ Ioc 0 (n/(2*d)), f (2*d*j) := by
  rw [Nat.mul_comm 2 d, ← Nat.div_div_eq_div_mul]
  refine sum_bij' (fun j _ => j/2) (fun k _ => 2*k) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨h,hj'⟩ := mem_filter.mp hj
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hj') (by decide),Nat.div_le_div_right hu⟩
  · intro k hk
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,dvd_mul_right _ _⟩
  · exact fun j hj => Nat.mul_div_cancel' (mem_filter.mp hj).2
  · exact fun k _ => Nat.mul_div_cancel_left k (by decide)
  · intro j hj
    rw [mul_assoc,Nat.mul_div_cancel' (mem_filter.mp hj).2]

private theorem fold_odd_sum (n D : ℕ) (f : ℕ → ℝ) (hn : 1 ≤ n) (hd : 1 ≤ D) :
    (∑ d ∈ (Ioc 0 D).filter (fun d => ¬ 2 ∣ d), (μ d:ℝ) *
      ((∑ j ∈ Ioc 0 (n/d), f (d*j)) - ∑ j ∈ Ioc 0 (n/(2*d)), f (2*d*j))) =
    f 1 + ∑ k ∈ (Ioc D n).filter (fun k => ¬ 2 ∣ k), directCoeff D k * f k := by
  have hs := direct_invert n D (fun k => if ¬ 2 ∣ k then f k else 0) hn hd
  simp only [show ¬ (2:ℕ) ∣ 1 by decide, not_false_eq_true, ite_true, mul_ite, mul_zero] at hs
  rw [sum_filter, sum_filter]
  refine Eq.trans ?_ hs
  refine sum_congr rfl fun d _ => ?_
  by_cases h : 2 ∣ d
  · simp [Nat.prime_two.dvd_mul,h]
  · rw [ite_eq_left h, ← fold_even_sum, ← sum_filter_add_sum_filter_not (Ioc 0 (n/d))
      (fun j => 2 ∣ j) (fun j => f (d*j)), add_sub_cancel_left, sum_filter]
    simp only [Nat.prime_two.dvd_mul,h,false_or]

private theorem fold_cost (D : ℕ) (f : ℕ → ℝ) (h : ∀ d ∈ Ioc 0 D, |f d| ≤ 2) :
    |∑ d ∈ (Ioc 0 D).filter (fun d => ¬ 2 ∣ d), (μ d : ℝ) * f d| ≤ 2*D := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ (Ioc 0 D).filter (fun d => ¬ 2 ∣ d), (2:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_mul]
      have hμ : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans (h d (mem_filter.mp hd).1)
    _ ≤ ∑ _d ∈ Ioc 0 D, (2:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; norm_num)
    _ = _ := by simp; ring

theorem fold_prefix_bound (D t : ℕ) (hd : 1 ≤ D) :
    |foldPrefix D t - (t:ℝ)/2 * foldSlope D| ≤ 2*D+1 := by
  by_cases ht : t = 0
  · simp [ht,foldPrefix]
    positivity
  have hi : (∑ d ∈ (Ioc 0 D).filter (fun d => ¬ 2 ∣ d), (μ d:ℝ) *
      (((t/d:ℕ):ℝ) - ((t/(2*d):ℕ):ℝ))) = 1 + foldPrefix D t := by
    simpa [foldPrefix] using fold_odd_sum t D (fun _ => 1) (Nat.one_le_iff_ne_zero.mpr ht) hd
  have h : |1 + foldPrefix D t - (t:ℝ)/2 * foldSlope D| ≤ 2*D := by
    rw [← hi, foldSlope, mul_sum, ← sum_sub_distrib]
    simp_rw [show ∀ d : ℕ, (t:ℝ)/2 * ((μ d:ℝ)/d) =
      (μ d:ℝ) * ((t:ℝ)/d - (t:ℝ)/↑(2*d:ℕ)) from fun d => by
        push_cast
        rw [div_mul_eq_div_div]
        ring, ← mul_sub]
    refine fold_cost D _ fun d hh => ?_
    have hp := (mem_Ioc.mp hh).1
    have h₁ := row_floor t d hp
    have h₂ := row_floor t (2*d) (by omega)
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂]
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem fold_slope_bound (D : ℕ) (hd : 1 ≤ D) : |foldSlope D| ≤ 6 := by
  have h := fold_prefix_bound D D hd
  simp only [foldPrefix, Ioc_self, filter_empty, sum_empty, zero_sub, abs_neg, abs_mul,
    abs_of_nonneg (show 0 ≤ (D:ℝ)/2 by positivity)] at h
  have hp : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ (show 0 < (D:ℝ)/2 by positivity)
  linarith

private theorem fold_reciprocal (n d : ℕ) :
    ∑ j ∈ Ioc 0 (n/d), (n:ℝ)/↑(d*j) = (n:ℝ)/d * (harmonic (n/d):ℝ) := by
  have hs : Icc 1 (n/d) = Ioc 0 (n/d) := by ext; simp; omega
  rw [harmonic_eq_sum_Icc, hs, Rat.cast_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul, div_mul_eq_div_div]
  simp only [div_eq_mul_inv]

private theorem fold_log_split (n D : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)/2 * (foldSlope D * (log (2*n/((D:ℝ)*2+1)) + eulerMascheroniConstant)
      + foldMoment D) =
    (∑ d ∈ (Ioc 0 D).filter (fun d => ¬ 2 ∣ d), (μ d:ℝ) *
      ((n:ℝ)/d * (log ((n:ℝ)/d) + eulerMascheroniConstant) -
       (n:ℝ)/↑(2*d:ℕ) * (log ((n:ℝ)/↑(2*d:ℕ)) + eulerMascheroniConstant))) - n := by
  rw [foldSlope, foldMoment, ← add_sub_assoc, mul_sub, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    sum_mul, ← sum_add_distrib, mul_sum]
  congr 1
  refine sum_congr rfl fun d h => ?_
  have hd := (mem_Ioc.mp (mem_filter.mp h).1).1
  push_cast
  simp only [log_div (show 2*(n:ℝ) ≠ 0 by positivity) (show (D:ℝ)*2+1 ≠ 0 by positivity),
    log_div (show (D:ℝ)*2+1 ≠ 0 by positivity) (show (d:ℝ) ≠ 0 by positivity),
    log_div (show (n:ℝ) ≠ 0 by positivity) (show (d:ℝ) ≠ 0 by positivity),
    log_div (show (n:ℝ) ≠ 0 by positivity) (show 2*(d:ℝ) ≠ 0 by positivity),
    log_mul (show (2:ℝ) ≠ 0 by norm_num) (show (n:ℝ) ≠ 0 by positivity),
    log_mul (show (2:ℝ) ≠ 0 by norm_num) (show (d:ℝ) ≠ 0 by positivity)]
  rw [div_mul_eq_div_div]
  ring

/-- Each odd divisor contributes a pair of harmonic errors, each of
magnitude at most one. -/
theorem fold_inverse (n D : ℕ) (hd : 1 ≤ D) (hn : 2*D ≤ n) :
    |(∑ k ∈ (Ioc D n).filter (fun k => ¬ 2 ∣ k), directCoeff D k * ((n:ℝ)/k)) -
      (n:ℝ)/2 * (foldSlope D * (log (2*n/((D:ℝ)*2+1)) + eulerMascheroniConstant)
        + foldMoment D)| ≤ 2*D := by
  have hi := fold_odd_sum n D (fun k => (n:ℝ)/k) (by omega) hd
  simp only [fold_reciprocal, Nat.cast_one, div_one] at hi
  rw [fold_log_split n D (by omega), sub_sub_eq_add_sub, add_comm _ (n:ℝ), ← hi,
    ← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine fold_cost D _ fun d h => ?_
  obtain ⟨hl,hu⟩ := mem_Ioc.mp h
  have h₁ := row_harmonic n d hl (by omega)
  have h₂ := row_harmonic n (2*d) (by omega) (by omega)
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem fold_area (n D : ℕ) (hd : 1 ≤ D) (hn : 2*D ≤ n) :
    |(∑ k ∈ (Ioc D n).filter (fun k => ¬ 2 ∣ k),
        directCoeff D k * ((n:ℝ)/k - (1+eulerMascheroniConstant))) -
      (n:ℝ)/2 * (foldSlope D * (log (2*n/((D:ℝ)*2+1)) - 1) + foldMoment D)| ≤
      8*((D:ℝ)+1) := by
  have hg : |1 + eulerMascheroniConstant| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [one_half_lt_eulerMascheroniConstant,
      eulerMascheroniConstant_lt_two_thirds]
  have h₀ := fold_inverse n D hd hn
  have h₁ := mul_le_mul (fold_prefix_bound D n hd) hg (abs_nonneg _) (by positivity)
  rw [← abs_mul,foldPrefix] at h₁
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [abs_le] at h₀ h₁ ⊢
  constructor <;> linarith only [h₀,h₁,Nat.cast_nonneg (α := ℝ) D]

/-- At twice the cutoff all the retained coefficients are single
Möbius values up to sign. Each reciprocal weight costs at most two. -/
private theorem fold_first_strip (D : ℕ) (hd : 1 ≤ D) :
    |∑ k ∈ (Ioc D (2*D)).filter (fun k => ¬ 2 ∣ k),
      directCoeff D k * ((↑(2*D:ℕ):ℝ)/k)| ≤ 2*D := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ (Ioc D (2*D)).filter (fun k => ¬ 2 ∣ k), (2:ℝ) := by
      refine sum_le_sum fun k h => ?_
      obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp h).1
      rw [row_strip_coeff D k hd hl (by omega), abs_mul, abs_neg,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ (↑(2*D:ℕ):ℝ)/k)]
      have hμ : |(μ k:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := k))
      refine (mul_le_of_le_one_left (by positivity) hμ).trans ?_
      have hk : 0 < k := by omega
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (show 2*D ≤ 2*k by omega)
    _ ≤ ∑ _k ∈ Ioc D (2*D), (2:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; norm_num)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2*D-D = D by omega]
      ring

theorem fold_moment_bound (D : ℕ) (hd : 1 ≤ D) : |foldMoment D| ≤ 30 := by
  have h₀ := fold_inverse (2*D) D hd le_rfl
  have h₁ := fold_first_strip D hd
  have he : (↑(2*D:ℕ):ℝ)/2 = D := by push_cast; ring
  rw [he] at h₀
  have hp : |foldSlope D * (log (2*↑(2*D:ℕ)/((D:ℝ)*2+1)) + eulerMascheroniConstant)
      + foldMoment D| ≤ 4 := by
    apply le_of_mul_le_mul_left _ (show 0 < (D:ℝ) by positivity)
    nth_rw 1 [← abs_of_pos (show (0:ℝ) < D by positivity)]
    rw [← abs_mul]
    rw [abs_le] at h₀ h₁ ⊢
    constructor <;> linarith only [h₀,h₁]
  have harg : |log (2*↑(2*D:ℕ)/((D:ℝ)*2+1)) + eulerMascheroniConstant| ≤ 3 := by
    have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
    have hl : (1:ℝ) ≤ 2*↑(2*D:ℕ)/((D:ℝ)*2+1) := by
      rw [le_div_iff₀ (by positivity)]
      push_cast
      linarith
    have hu : 2*↑(2*D:ℕ)/((D:ℝ)*2+1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      linarith
    rw [abs_le]
    constructor <;> linarith [log_nonneg hl, (log_le_self (by positivity)).trans hu,
      one_half_lt_eulerMascheroniConstant,eulerMascheroniConstant_lt_two_thirds]
  have hs := mul_le_mul (fold_slope_bound D hd) harg (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hs
  rw [abs_le] at hp hs ⊢
  constructor <;> linarith only [hp,hs]

end PrimeGeometry.Layers
