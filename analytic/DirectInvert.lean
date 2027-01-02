module

public import NestSharp

/-!
# Truncated Möbius inversion

A sum over multiples of each d ≤ D counts f(k) with the Möbius
weight of all divisors of k up to D. For k ≤ D this is the full
divisor sum, so only k = 1 survives.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable def directCoeff (D k : ℕ) : ℝ :=
  ∑ d ∈ k.divisors.filter (fun d => d ≤ D), (μ d : ℝ)

private theorem direct_complete {D k : ℕ} (hk : k ≤ D) :
    directCoeff D k = if k = 1 then 1 else 0 := by
  have hs : k.divisors.filter (fun d => d ≤ D) = k.divisors :=
    filter_true_of_mem fun _ hd => (Nat.divisor_le hd).trans hk
  rw [directCoeff, hs, ← one_apply (R := ℝ), ← coe_moebius_mul_coe_zeta, coe_mul_zeta_apply]
  simp only [intCoe_apply]

private theorem direct_multiples (n d : ℕ) (f : ℕ → ℝ) (hd : 0 < d) :
    (∑ k ∈ Ioc 0 n with d ∣ k, f k) = ∑ j ∈ Ioc 0 (n/d), f (d*j) := by
  refine sum_bij' (fun k _ => k/d) (fun j _ => d*j) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨h,hdk⟩ := mem_filter.mp hk
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hdk) hd, Nat.div_le_div_right hu⟩
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
    have h := (Nat.le_div_iff_mul_le hd).mp hu
    rw [mul_comm] at h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd hl,h⟩,dvd_mul_right _ _⟩
  · exact fun k hk => Nat.mul_div_cancel' (mem_filter.mp hk).2
  · exact fun j _ => Nat.mul_div_cancel_left _ hd
  · intro k hk
    rw [Nat.mul_div_cancel' (mem_filter.mp hk).2]

/-- Only the truncated divisor sums beyond D remain after inversion.
When D ≥ n the remainder is empty. -/
theorem direct_invert (n D : ℕ) (f : ℕ → ℝ) (hn : 1 ≤ n) (hd : 1 ≤ D) :
    (∑ d ∈ Ioc 0 D, (μ d : ℝ) * ∑ j ∈ Ioc 0 (n/d), f (d*j)) =
      f 1 + ∑ k ∈ Ioc D n, directCoeff D k * f k := by
  have hdiv (k : ℕ) (hk : k ∈ Ioc 0 n) :
      directCoeff D k = ∑ d ∈ Ioc 0 D, if d ∣ k then (μ d : ℝ) else 0 := by
    rw [directCoeff, ← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext d
    have hpos := (mem_Ioc.mp hk).1
    simp only [mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_mem_divisors h.1,h.2⟩,Nat.dvd_of_mem_divisors h.1⟩,
      fun h => ⟨Nat.mem_divisors.mpr ⟨h.2,hpos.ne'⟩,h.1.2⟩⟩
  calc
    _ = ∑ k ∈ Ioc 0 n, directCoeff D k * f k := by
      have hexpand : (∑ k ∈ Ioc 0 n, directCoeff D k * f k) =
          ∑ k ∈ Ioc 0 n, (∑ d ∈ Ioc 0 D, if d ∣ k then (μ d : ℝ) else 0) * f k :=
        sum_congr rfl fun k hk => congrArg (· * f k) (hdiv k hk)
      rw [hexpand]
      simp only [sum_mul,ite_mul,zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun d hd' => ?_
      rw [← sum_filter, ← mul_sum, direct_multiples n d f (mem_Ioc.mp hd').1]
    _ = _ := by
      have htail : Ioc (min D n) n = Ioc D n := by
        ext k
        simp only [mem_Ioc]; omega
      rw [← sum_Ioc_consecutive _ (Nat.zero_le (min D n)) (min_le_right D n), htail]
      congr 1
      rw [sum_eq_single_of_mem 1 (mem_Ioc.mpr ⟨by decide, le_min hd hn⟩)]
      · simp [direct_complete hd]
      · intro k hk hne
        rw [direct_complete ((mem_Ioc.mp hk).2.trans (min_le_left D n)), ite_eq_right hne, zero_mul]

end PrimeGeometry.Layers
