module

public import StairDiv

/-! # The signed change between consecutive square heights -/

@[expose] public section

namespace PrimeGeometry.Layers

/-- Growth relative to the line of slope three across the strip from m² to (m+1)². -/
noncomputable def stripChange (m : ℕ) : ℝ :=
  Real.log (stairPeriod ((m+1)^2)) - Real.log (stairPeriod (m^2)) - 3*(2*(m:ℝ)+1)

end PrimeGeometry.Layers
