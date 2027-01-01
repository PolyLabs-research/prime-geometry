module

public import FrontBound

/-!
# Two sources for the coefficient of the same prime row

At quotient t, the original shifted group and the new copies of its
first interval can both be read using differences of parity indicators.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

noncomputable def parityGap (u v t : ℕ) : ℝ :=
  (↑(t/u % 2) : ℝ) - (↑(t/v % 2) : ℝ)

noncomputable def oldWave (m a r t : ℕ) : ℝ :=
  -∑ q ∈ Ico a (2*a), bandWeight m q * ∑ i ∈ Ioc 0 r,
    removalWeight i * parityGap (q*i) ((q+1)*i) t

noncomputable def copyWave (m a d e t : ℕ) : ℝ :=
  removalWeight d * removalWeight (5 * overlapLevel m) * parityGap (a*e) (a*d) t

noncomputable def combinedWave (m a r d e t : ℕ) : ℝ :=
  oldWave m a r t + copyWave m a d e t

end PrimeGeometry.Layers
