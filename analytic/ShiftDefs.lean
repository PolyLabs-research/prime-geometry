module

public import CombinedBarrier

/-!
# Reusing a fixed set of bands at smaller heights

Here m selects the weights, and n is the height at which the
prime errors are sampled. The start a and all weights stay fixed
during the dilation in n.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

noncomputable def frozenBand (m a : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ Ico a (2*a), bandWeight m q * bandDiff f n q

theorem frozenBand_square (m a : ℕ) (f : ℕ → ℝ) :
    frozenBand m a f (m^2) = bandTotal m a (2*a) f := rfl

/-- The sign is chosen to approximate the original signed group. -/
noncomputable def shiftedBand (m a r : ℕ) (f : ℕ → ℝ) : ℝ :=
  -∑ d ∈ Ioc r (m^2), depthWeight r d * frozenBand m a f (m^2/d)

/-- Push the upper row endpoint down to the floor at the smaller of the cubic cutoff and the early-group boundary. -/
noncomputable def shiftLimit (m : ℕ) : ℕ := min ((overlapCut m)^3) (Nat.sqrt (overlapCut m * m))

noncomputable def shiftDepth (m a : ℕ) : ℕ := shiftLimit m / a

end PrimeGeometry.Layers
