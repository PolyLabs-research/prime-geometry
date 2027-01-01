module

public import OverlapMask

/-!
# Cancelling two smaller scales

Adding the weights at half height and subtracting those at one third
height removes the second and third copies of the comparison.
-/

@[expose] public section

namespace PrimeGeometry.Layers

/-- The combined weight at a row of quotient q. -/
def deepMask (q : ℕ) : ℤ := overlapMask q + overlapMask (q/2) - overlapMask (q/3)

theorem deepMask_period (q : ℕ) : deepMask (q + 720) = deepMask q := by
  have h : Function.Periodic overlapMask 120 := overlapMask_period
  have shift (q k : ℕ) : overlapMask (q + k*120) = overlapMask q := h.nat_mul k q
  have hh : (q+720)/2 = q/2 + 3*120 := Nat.add_mul_div_left q 360 (by decide : 0 < 2)
  have ht : (q+720)/3 = q/3 + 2*120 := Nat.add_mul_div_left q 240 (by decide : 0 < 3)
  unfold deepMask
  rw [hh, ht, shift, shift, show 720 = 6 * 120 by rfl, shift]

/-- The two weights −5 and −4 occur together in this order only once
in each period, at positions 35 and 36. -/
private theorem deepMask_unique : ∀ p : Fin 720, deepMask (35 + p.val) = -5 →
    deepMask (36 + p.val) = -4 → p.val = 0 := by
  decide +kernel

theorem deepMask_minimal {p : ℕ} (hp : 0 < p)
    (h : ∀ q, deepMask (q + p) = deepMask q) : 720 ≤ p := by
  by_contra! lt
  exact hp.ne' (deepMask_unique ⟨p, lt⟩ (h 35) (h 36))

private theorem deepMask_check : ∀ p : Fin 720, |deepMask p| ≤ 6 := by
  decide +kernel

theorem deepMask_bound (q : ℕ) : |deepMask q| ≤ 6 := by
  have h : Function.Periodic deepMask 720 := deepMask_period
  have he : deepMask q = deepMask (q%720) := by
    exact (congrArg deepMask (Nat.mod_add_div' q 720).symm).trans (h.nat_mul _ _)
  rw [he]
  exact deepMask_check ⟨_, Nat.mod_lt q (by decide)⟩

/-- The next possible nonzero weight after the first comparison is at 12. -/
theorem deepMask_gap (q : ℕ) (hl : 6 ≤ q) (hh : q < 12) : deepMask q = 0 := by
  interval_cases q <;> decide +kernel

end PrimeGeometry.Layers
