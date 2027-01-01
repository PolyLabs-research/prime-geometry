module

public import NeighbourBands

/-!
# Comparing the density of prime logarithms in adjacent bands

Average the weights over integer rows, counting the exact number of
rows in each quotient band. The resulting centred weights add to zero.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

noncomputable def bandLength (m q : ℕ) : ℝ := bandDiff Nat.cast (m^2) q

noncomputable def bandPrime (m q : ℕ) : ℝ :=
  bandDiff (fun j => Chebyshev.theta j) (m^2) q

noncomputable def bandDensity (m q : ℕ) : ℝ := bandPrime m q / bandLength m q

noncomputable def blockLength (m a : ℕ) : ℝ :=
  (↑(m^2/a : ℕ) : ℝ) - (↑(m^2/(2*a) : ℕ) : ℝ)

noncomputable def blockDensity (m a : ℕ) : ℝ :=
  (Chebyshev.theta (↑(m^2/a : ℕ)) - Chebyshev.theta (↑(m^2/(2*a) : ℕ))) / blockLength m a

noncomputable def blockDrift (m a : ℕ) : ℝ :=
  ∑ q ∈ Ico a (2*a), bandWeight m q * bandLength m q

noncomputable def meanWeight (m a : ℕ) : ℝ := blockDrift m a / blockLength m a

noncomputable def centredPrefix (m a t : ℕ) : ℝ :=
  ∑ q ∈ Ico a t, (bandWeight m q - meanWeight m a) * bandLength m q

noncomputable def neighbourComparison (m a : ℕ) : ℝ :=
  ∑ q ∈ Ico a (2*a), centredPrefix m a (q+1) * (bandDensity m q - bandDensity m (q+1))

end PrimeGeometry.Layers
