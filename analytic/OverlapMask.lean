module

public import AlternatingRows

/-!
# Weights of the overlapping interval comparisons

An integer row with quotient q occurs at the three endpoints for
⌊q/4⌋, ⌊q/5⌋ and ⌊q/3⌋ consecutive scales. Alternating the signs keeps
only their parities. The resulting weights repeat every 120 quotients.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- Signed weight remaining at quotient q after combining all scales. -/
def overlapMask (q : ℕ) : ℤ :=
  3 * (↑(q / 4 % 2) : ℤ) - 2 * ↑(q / 5 % 2) - ↑(q / 3 % 2)

theorem overlapMask_bound (q : ℕ) : |overlapMask q| ≤ 3 := by
  unfold overlapMask
  rw [abs_le]
  omega

theorem overlapMask_period (q : ℕ) : overlapMask (q + 120) = overlapMask q := by
  have shift (d k : ℕ) (hd : 0 < d) (hk : 120 = d * (2*k)) :
      (q+120) / d % 2 = q / d % 2 := by
    rw [hk, Nat.add_mul_div_left _ _ hd, Nat.add_mul_mod_self_left]
  unfold overlapMask
  rw [shift 4 15 (by decide) rfl, shift 5 12 (by decide) rfl, shift 3 20 (by decide) rfl]

/-- Among 120 consecutive positions, only the start of a period
begins with the four coefficients 0, 0, 0, −1. -/
private theorem start_unique : ∀ p : Fin 120, overlapMask p = 0 →
    overlapMask (1 + p.val) = 0 → overlapMask (2 + p.val) = 0 →
    overlapMask (3 + p.val) = -1 → p.val = 0 := by
  decide +kernel

/-- No smaller positive shift preserves the weights. -/
theorem overlapMask_minimal {p : ℕ} (hp : 0 < p)
    (h : ∀ q, overlapMask (q + p) = overlapMask q) : 120 ≤ p := by
  by_contra! lt
  have h₀ := h 0
  rw [zero_add] at h₀
  exact hp.ne' (start_unique ⟨p, lt⟩ h₀ (h 1) (h 2) (h 3))

/-- The weights cancel exactly over a complete period. -/
theorem overlapMask_sum : ∑ q ∈ range 120, overlapMask q = 0 := by
  decide +kernel

/-- Exactly 32 of the 120 quotient classes disappear. -/
theorem overlapMask_zeros :
    ((range 120).filter fun q => overlapMask q = 0).card = 32 := by
  decide +kernel

end PrimeGeometry.Layers
