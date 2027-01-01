module

public import NeighbourTarget

/-!
# Stretches of constant sign in the centred prefix

The coefficient on the comparison from q to q+1 is p (q+1).
A zero counts as a break and contributes nothing. We use labels
from the entire sequence, then restrict the sums to the chosen block.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- Adjacent nonzero entries share a label precisely when they have
the same sign. Each break increments the label by one. -/
noncomputable def runIndex (p : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if 0 < p n * p (n+1) then runIndex p n else runIndex p n + 1

/-- The signed subtotal for a single stretch. -/
noncomputable def runValue (p v : ℕ → ℝ) (a b i : ℕ) : ℝ :=
  ∑ q ∈ Ico a b, if runIndex p (q+1) = i then p (q+1) * (v q - v (q+1)) else 0

/-- Absolute values enter only after the subtotals have been formed. -/
noncomputable def runMass (p v : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ i ∈ range (b+1), |runValue p v a b i|

/-- Apply the sign partition to the prime log densities. -/
noncomputable def stretchMass (m a : ℕ) : ℝ :=
  runMass (centredPrefix m a) (bandDensity m) a (2*a)

end PrimeGeometry.Layers
