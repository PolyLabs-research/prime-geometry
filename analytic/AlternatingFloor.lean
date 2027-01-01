module

public import Mathlib.NumberTheory.Chebyshev

/-! # Alternating samples at integer quotients -/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- Summing at all denominators then subtracting twice the even denominators
gives the alternating sum at the reciprocal scales. -/
noncomputable def alt (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ d ∈ Ioc 0 n, f (n / d)) - 2 * ∑ d ∈ Ioc 0 (n / 2), f ((n / 2) / d)

theorem alternating_prefix (g : ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ Ioc 0 n, g d) - 2 * ∑ d ∈ Ioc 0 (n / 2), g (2*d) =
      ∑ i ∈ range n, (-1:ℝ)^i * g (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih, sum_Ioc_succ_top (Nat.zero_le n)]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have hs : (-1:ℝ)^n = 1 := by
        conv_lhs => arg 2; rw [show n = 2*(n/2) by omega]
        rw [pow_mul]; norm_num
      rw [hs, show (n+1)/2 = n/2 by omega]
      ring
    · have hs : (-1:ℝ)^n = -1 := by
        conv_lhs => arg 2; rw [show n = 2*(n/2)+1 by omega]
        rw [pow_succ, pow_mul]; norm_num
      rw [hs, show (n+1)/2 = n/2+1 by omega, sum_Ioc_succ_top (Nat.zero_le (n/2)),
        show 2*(n/2+1) = n+1 by omega]
      ring

theorem alt_eq (n : ℕ) (f : ℕ → ℝ) :
    alt n f = ∑ i ∈ range n, (-1:ℝ)^i * f (n / (i+1)) := by
  simpa only [alt, Nat.div_div_eq_div_mul] using alternating_prefix (fun d => f (n/d)) n

end PrimeGeometry.Layers
