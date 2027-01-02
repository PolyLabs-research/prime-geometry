module

public import RowMoment

/-!
# Estimating the cumulative divisor weight and complete prime rows

Rounding each quotient costs at most one per divisor. In the opposite
direction a complete family of prime-power rows is a log factorial,
with logarithmic error even at a nonintegral right endpoint.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem row_floor (t d : ℕ) (hd : 1 ≤ d) :
    |(↑(t/d) : ℝ) - (t:ℝ)/d| ≤ 1 := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr Nat.cast_div_le), sub_le_iff_le_add',
    div_le_iff₀ (by positivity), add_mul, one_mul]
  exact_mod_cast (Nat.lt_div_mul_add hd).le

/-- The additional unit accounts for removing the index 1. -/
theorem row_prefix_linear (D t : ℕ) (hd : 1 ≤ D) :
    |directPrefix D t - t * rowSlope D| ≤ (D:ℝ)+1 := by
  by_cases ht : t = 0
  · simp [ht, directPrefix]
    positivity
  have hi : (∑ d ∈ Ioc 0 D, (μ d:ℝ) * ((t/d:ℕ):ℝ)) = 1 + directPrefix D t := by
    simpa [directPrefix] using direct_invert t D (fun _ => 1) (Nat.one_le_iff_ne_zero.mpr ht) hd
  have h : |1 + directPrefix D t - t * rowSlope D| ≤ (D:ℝ) := by
    rw [← hi, rowSlope, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _d ∈ Ioc 0 D, (1:ℝ) := by
        refine sum_le_sum fun d h => ?_
        rw [show (t:ℝ) * ((μ d:ℝ)/d) = (μ d:ℝ) * ((t:ℝ)/d) by ring, ← mul_sub, abs_mul]
        have hμ : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
        exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans (row_floor t d (mem_Ioc.mp h).1)
      _ = _ := by simp
  rw [abs_le] at h ⊢
  constructor <;> linarith

/-- Exchange the axes in the lattice of products at most n / d.
Any extra rows up to J have zero multiplicity. -/
theorem row_factorial (n d J : ℕ) (hj : n/d ≤ J) :
    (∑ j ∈ Ioc 0 J, vonMangoldt j * (↑(n/j/d) : ℝ)) = log (((n/d).factorial : ℕ) : ℝ) := by
  let q := n/d
  have hd (j : ℕ) : n/j/d = q/j := by
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  have hsum (j : ℕ) :
      vonMangoldt j * (↑(n/j/d) : ℝ) = ∑ _k ∈ Ioc 0 (q/j), vonMangoldt j := by
    simp [hd, mul_comm]
  simp_rw [hsum]
  rw [← sum_psi_quotients]
  simp_rw [Chebyshev.psi, Nat.floor_natCast]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.2,z.1⟩) (fun z _ => ⟨z.2,z.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨j,k⟩ h
    simp only [mem_sigma, mem_Ioc] at h ⊢
    have he := (Nat.le_div_iff_mul_le h.1.1).mp h.2.2
    exact ⟨⟨h.2.1,h.2.2.trans (Nat.div_le_self _ _)⟩,h.1.1,
      (Nat.le_div_iff_mul_le h.2.1).mpr (by rwa [mul_comm])⟩
  · rintro ⟨k,j⟩ h
    simp only [mem_sigma, mem_Ioc] at h ⊢
    have he := (Nat.le_div_iff_mul_le h.1.1).mp h.2.2
    exact ⟨⟨h.2.1,(h.2.2.trans (Nat.div_le_self _ _)).trans hj⟩,h.1.1,
      (Nat.le_div_iff_mul_le h.2.1).mpr (by rwa [mul_comm])⟩
  · intro z _
    rfl
  · intro z _
    rfl

/-- A factorial estimate uniform across each real cell. -/
theorem row_factorial_bound (n d : ℕ) (hd : 1 ≤ d) (hn : d ≤ n) :
    |log (((n/d).factorial : ℕ) : ℝ) - (n:ℝ)/d * (log ((n:ℝ)/d) - 1)| ≤ 4 + log (n:ℝ) := by
  have hb := direct_block_bound n d hd
  have hh := row_harmonic n d hd hn
  have hg : |1 + eulerMascheroniConstant| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [one_half_lt_eulerMascheroniConstant,
      eulerMascheroniConstant_lt_two_thirds]
  have hf := (mul_le_of_le_one_right (abs_nonneg _) (row_floor n d hd)).trans hg
  rw [← abs_mul] at hf
  unfold directBlock at hb
  rw [abs_le] at hb hh hf ⊢
  constructor <;> linarith only [hb, hh, hf]

end PrimeGeometry.Layers
