module

public import DirectHarm
public import DirectInvert

/-!
# Compressing the selected reading by equal products

Each block sums the prime powers up to n/(dj) over j. Keeping
the real quotient in the linear part makes its error logarithmic.
After cancellation only terms at indices above D remain.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def directValue (n k : ℕ) : ℝ :=
  Chebyshev.psi ↑(n/k) - (n:ℝ)/k + (1 + eulerMascheroniConstant)

noncomputable def directTail (n D : ℕ) : ℝ :=
  ∑ k ∈ Ioc D n, directCoeff D k * directValue n k

theorem direct_block_exact (n d : ℕ) :
    ∑ j ∈ Ioc 0 (n/d), directValue n (d*j) = directBlock n d := by
  have h : (∑ j ∈ Ioc 0 (n/d), (n:ℝ)/↑(d*j)) = (n:ℝ)/d * (harmonic (n/d):ℝ) := by
    have hs : Icc 1 (n/d) = Ioc 0 (n/d) := by ext; simp; omega
    rw [harmonic_eq_sum_Icc, hs, Rat.cast_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Rat.cast_inv, Rat.cast_natCast,Nat.cast_mul,div_mul_eq_div_div]
    simp only [div_eq_mul_inv]
  unfold directValue directBlock
  simp only [sum_add_distrib,sum_sub_distrib,← Nat.div_div_eq_div_mul,
    sum_psi_quotients, h,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  ring

theorem direct_exact (n D : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ D) :
    directValue n 1 + directTail n D =
      ∑ d ∈ Ioc 0 D, (μ d : ℝ) * directBlock n d := by
  rw [directTail,← direct_invert n D (directValue n) hn hd]
  simp_rw [direct_block_exact]

theorem direct_block_cost (n D : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ D) :
    |directValue n 1 + directTail n D| ≤ (D:ℝ) * (1 + log (n:ℝ)) := by
  rw [direct_exact n D hn hd]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Ioc 0 D, (1 + log (n:ℝ)) := by
      refine sum_le_sum fun d h => ?_
      rw [abs_mul]
      have hμ : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans
        (direct_block_bound _ _ (mem_Ioc.mp h).1)
    _ = _ := by simp; ring

noncomputable def directPair (y v D : ℕ) : ℝ := 2 * directTail y D - directTail v D

/-- All terms except the signed tail are controlled by factorial
estimates and the correction for higher prime powers. -/
theorem direct_pair_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y v D : ℕ, 1 ≤ v → v ≤ y → 1 ≤ D →
    |2 * thetaError y - thetaError v + directPair y v D| ≤
      3 * D * (1 + log (y:ℝ)) + C * √(y:ℝ) + 2 := by
  obtain ⟨C,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hC : 0 ≤ C := by simpa [Chebyshev.psi_one, Chebyshev.theta_one] using hc 1
  refine ⟨3*C,by positivity,?_⟩
  intro y v D hv hvy hd
  have hb (n : ℕ) (hn : 1 ≤ n) (hny : n ≤ y) :
      |thetaError n + (1 + eulerMascheroniConstant) + directTail n D| ≤
        D * (1 + log (y:ℝ)) + C * √(y:ℝ) := by
    have h := direct_block_cost n D hn hd
    have hl := log_le_log (by positivity : 0 < (n:ℝ)) (Nat.cast_le.mpr hny)
    have hr := sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr hny)
    have hs : |Chebyshev.psi n - Chebyshev.theta n| ≤ C * √(y:ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _))]
      exact (hc _).trans (mul_le_mul_of_nonneg_left hr hC)
    unfold thetaError
    simp only [directValue,Nat.div_one,Nat.cast_one,div_one] at h
    rw [abs_le] at h hs ⊢
    constructor <;> linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) D)]
  unfold directPair
  have hy := abs_le.mp (hb y (hv.trans hvy) le_rfl)
  have hv' := abs_le.mp (hb v hv hvy)
  rw [abs_le]
  constructor <;> linarith only [hy,hv',one_half_lt_eulerMascheroniConstant,
    eulerMascheroniConstant_lt_two_thirds]

end PrimeGeometry.Layers
