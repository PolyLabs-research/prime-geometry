module

public import ShiftDefs

/-!
# Exact row support after shifting a band

The first band endpoint at dilation d is ⌊m²/(da)⌋. The strict
lower bound d > ⌊shiftLimit m / a⌋ puts every sample at or below
⌊m²/(shiftLimit m + 1)⌋, even if the two floors agree.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem frozenBand_congr_of_endpoint (m a n b : ℕ) (ha : 1 ≤ a)
    (hb : n/a ≤ b) (f g : ℕ → ℝ) (h : ∀ j, j ≤ b → f j = g j) :
    frozenBand m a f n = frozenBand m a g n := by
  unfold frozenBand
  refine sum_congr rfl fun q hq => ?_
  have h₁ := (mem_Ico.mp hq).1
  have hu : n/q ≤ b := (Nat.div_le_div_left h₁ ha).trans hb
  have hl : n/(q+1) ≤ b := (Nat.div_le_div_left (by omega : a ≤ q+1) ha).trans hb
  rw [bandDiff, bandDiff, h _ hu, h _ hl]

/-- The first surviving denominator already pushes all endpoints past
the cutoff in quotient space. -/
theorem shiftedBand_congr (m a : ℕ) (ha : 1 ≤ a) (f g : ℕ → ℝ)
    (h : ∀ j, j ≤ m^2/(shiftLimit m+1) → f j = g j) :
    shiftedBand m a (shiftDepth m a) f = shiftedBand m a (shiftDepth m a) g := by
  unfold shiftedBand
  refine congrArg Neg.neg (sum_congr rfl fun d hd => ?_)
  have hd' : shiftLimit m / a < d := (mem_Ioc.mp hd).1
  have hda : shiftLimit m + 1 ≤ d*a := (Nat.div_lt_iff_lt_mul ha).mp hd'
  have hend : m^2/d/a ≤ m^2/(shiftLimit m+1) := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_left hda (Nat.succ_pos _)
  rw [frozenBand_congr_of_endpoint m a _ _ ha hend f g h]

/-- A group already past the cutoff can be read unchanged. -/
theorem frozenBand_congr (m a : ℕ) (hs : 1 ≤ shiftLimit m) (ha : shiftLimit m ≤ a)
    (hp : 1 ≤ a) (f g : ℕ → ℝ) (h : ∀ j, j ≤ m^2/(shiftLimit m) → f j = g j) :
    frozenBand m a f (m^2) = frozenBand m a g (m^2) :=
  frozenBand_congr_of_endpoint m a _ _ hp (Nat.div_le_div_left ha hs) f g h

end PrimeGeometry.Layers
