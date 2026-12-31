import Spectrum

/-!
# Checks of the numerical side of the general counting theorem

These use the verified recurrence without enumerating legal words.
See SixExample.lean for a separate check directly from all 2,510 words.
-/

namespace PrimeGeometry.Layers

/-- The two spacings in the 1,301 example. In order, each triple
    gives the least visit period, descents, and number of cycles. -/
theorem two_spacings :
    census 13 [(4,3),(2,3)] = ⟨47,13,2⟩ ∧
    census 13 [(4,6),(2,3)] = ⟨94,26,6⟩ ∧
    census 13 [(2,10),(1,1),(1,1),(1,1),(1,6)] = ⟨94,12,2⟩ := by
  decide +kernel

/-- Include zero budget, a full budget and a mixture of blocked and
    unblocked visits. -/
theorem boundary_counts :
    spectrum 1 0 1 = 1 ∧ spectrum 4 4 2 = 8 ∧
    spectrum 6 5 2 = 26 ∧ spectrum 6 5 11 = 1 ∧ remaining 6 5 = 52 := by
  decide +kernel

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- All ten nonempty turn periods at twelve pairs. Their weighted
    total already exhausts all legal words. -/
theorem twelve_by_formula :
    let ts := [3,5,7,13,25,29,31,37,39,161]
    ts.map (spectrum 12 6) = [6,6,4,9,10,21,16,9,12,1] ∧
    (ts.map (spectrum 12 6)).sum = 94 ∧
    (ts.map fun t => spectrum 12 6 t * t).sum = 2510 ∧
    blockedTotal 12 6 = 2510 ∧ remaining 12 6 = 0 := by
  decide +kernel

/-- Six cycles of length 94 come from 2+2+1+1. Two more come from
    5+1, which gives the same period with a different descent count. -/
theorem thirteen_by_formula :
    spectrum 13 6 47 = 2 ∧ spectrum 13 6 94 = 8 := by
  decide +kernel

end PrimeGeometry.Layers
