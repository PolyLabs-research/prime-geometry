module

public import AlternatingFloor
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Nat.Choose.Central

/-!
# Alternating quotients of the Chebyshev function

Group the terms Λ(e) indexed by positive pairs with d e ≤ n by their
product. The divisor sum gives log(n!) after summation, so removing
twice the even denominators leaves a central binomial coefficient at
even heights and one additional factor at odd heights.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real

/-- Grouping the entries with fixed product replaces ψ by a divisor sum. -/
theorem sum_psi_quotients (n : ℕ) :
    ∑ d ∈ Ioc 0 n, Chebyshev.psi ↑(n / d) = log (n.factorial : ℝ) := by
  rw [← Real.sum_log_eq_log_factorial]
  simp_rw [Chebyshev.psi, Nat.floor_natCast, ← ArithmeticFunction.vonMangoldt_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun de _ => ⟨de.1 * de.2, de.2⟩) (fun me _ => ⟨me.1 / me.2, me.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d, e⟩ h
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisors] at *
    obtain ⟨⟨hd, -⟩, he, h⟩ := h
    have hde := Nat.mul_pos hd he
    exact ⟨⟨hde, by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp h⟩,
      dvd_mul_left _ _, hde.ne'⟩
  · rintro ⟨m, e⟩ h
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisors] at *
    obtain ⟨⟨hm, hmn⟩, he, -⟩ := h
    have he' := Nat.pos_of_dvd_of_pos he hm
    have hd := Nat.div_pos (Nat.le_of_dvd hm he) he'
    exact ⟨⟨hd, (Nat.div_le_self m e).trans hmn⟩, he',
      (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm, Nat.div_mul_cancel he]; exact hmn)⟩
  · rintro ⟨d, e⟩ h
    simp only [mem_sigma, mem_Ioc] at h
    simp only [Nat.mul_div_cancel d h.2.1]
  · rintro ⟨m, e⟩ h
    simp only [mem_sigma, Nat.mem_divisors] at h
    simp only [Nat.div_mul_cancel h.2.1]

/-- Exact alternating quotient sum with no error term. -/
theorem alt_psi_eq (n : ℕ) :
    alt n (fun j => Chebyshev.psi j) =
      log (n.factorial : ℝ) - 2 * log ((n / 2).factorial : ℝ) := by
  rw [alt, sum_psi_quotients, sum_psi_quotients]

/-- At an even height the ratio of factorials is the central binomial coefficient. -/
theorem alt_psi_central (m : ℕ) :
    alt (2*m) (fun j => Chebyshev.psi j) = log (m.centralBinom : ℝ) := by
  have h : m.centralBinom * m.factorial * m.factorial = (2*m).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.add_choose_mul_factorial_mul_factorial m m
  have hC : 0 < (m.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  have hF : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [alt_psi_eq, Nat.mul_div_cancel_left m (by decide), ← h, Nat.cast_mul, Nat.cast_mul,
    log_mul (by positivity) hF.ne', log_mul hC.ne' hF.ne']
  ring

/-- An odd height contributes an extra factor of the height itself. -/
theorem alt_psi_odd (m : ℕ) :
    alt (2*m+1) (fun j => Chebyshev.psi j) =
      log (↑(2*m : ℕ) + 1) + alt (2*m) (fun j => Chebyshev.psi j) := by
  have hF : 0 < ((2*m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2*m)
  rw [alt_psi_eq, alt_psi_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    log_mul (by positivity) hF.ne', show (2*m+1)/2 = 2*m/2 by omega]
  ring

/-- The central binomial coefficient is bounded by the sum of its row
and bounded below by the average entry. -/
theorem alt_psi_even_sides (m : ℕ) :
    -log (↑(2*m : ℕ) + 1) ≤ alt (2*m) (fun j => Chebyshev.psi j) - ↑(2*m : ℕ) * log 2 ∧
    alt (2*m) (fun j => Chebyshev.psi j) - ↑(2*m : ℕ) * log 2 ≤ 0 := by
  have hC : 0 < (m.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  have hi : log (m.centralBinom : ℝ) ≤ log ((4 : ℝ) ^ m) :=
    log_le_log hC (by exact_mod_cast Nat.centralBinom_le_four_pow m)
  have lo : log ((4 : ℝ) ^ m) ≤ log ((↑(2*m : ℕ) + 1) * (m.centralBinom : ℝ)) :=
    log_le_log (by positivity) (by exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom m)
  have hl : log ((4 : ℝ) ^ m) = ↑(2*m : ℕ) * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, log_pow]
  rw [hl] at hi
  rw [hl, log_mul (by positivity) hC.ne'] at lo
  rw [alt_psi_central]
  exact ⟨by linarith, sub_nonpos.mpr hi⟩

/-- The alternating sum has logarithmic error at every height, including zero. -/
theorem alt_psi_bound (n : ℕ) :
    |alt n (fun j => Chebyshev.psi j) - (n : ℝ) * log 2| ≤ log ((n : ℝ) + 1) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨lo, hi⟩ := alt_psi_even_sides m
    exact abs_le.mpr ⟨lo, hi.trans (log_nonneg (by simp))⟩
  · obtain ⟨lo, hi⟩ := alt_psi_even_sides m
    rw [alt_psi_odd, Nat.cast_add, Nat.cast_one]
    have h₁ : log 2 ≤ log (↑(2*m : ℕ) + 1 + 1) := log_le_log (by norm_num) (by linarith)
    have h₂ : log (↑(2*m : ℕ) + 1) ≤ log (↑(2*m : ℕ) + 1 + 1) :=
      log_le_log (by positivity) (by linarith)
    have h₃ : 0 ≤ log 2 := log_nonneg (by norm_num)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Specialization at even heights. -/
theorem alt_psi_even {m : ℕ} (_hm : 1 ≤ m) :
    |alt (2*m) (fun j => Chebyshev.psi j) - ↑(2*m : ℕ) * log 2| ≤ log (↑(2*m : ℕ) + 1) :=
  alt_psi_bound (2*m)

end PrimeGeometry.Layers
