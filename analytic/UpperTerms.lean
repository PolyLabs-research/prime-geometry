module

public import OverlapDepth

/-!
# Pairing consecutive hits in a quotient interval

Start at the low quotient A. Every full block of u consecutive
quotients contains a single hit. Pair even-numbered blocks with the
next block, keeping a possible last hit separate.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- The contribution at a single width before weighting. -/
noncomputable def upperAtom (z : ℕ → ℝ) (A b u x : ℕ) : ℝ :=
  ∑ t ∈ Ico A b, dilatedSign u (t+x) * z t

/-- Complete pairs start in blocks numbered 0, 2, 4, ... from A. -/
noncomputable def pairedAtom (z : ℕ → ℝ) (A b u x : ℕ) : ℝ :=
  ∑ t ∈ (Ico A b).filter (fun t => (t-A)/u % 2 = 0 ∧ t+u < b),
    dilatedSign u (t+x) * (z t - z (t+u))

/-- A hit without a partner must lie in the last u quotients. -/
noncomputable def edgeAtom (z : ℕ → ℝ) (A b u x : ℕ) : ℝ :=
  ∑ t ∈ (Ico A b).filter (fun t => (t-A)/u % 2 = 0 ∧ b ≤ t+u),
    dilatedSign u (t+x) * z t

end PrimeGeometry.Layers
