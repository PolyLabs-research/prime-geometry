module

public import NeighbourCriterion
public import NeighbourLocal

/-!
# A sufficient local bound on complete doubling blocks

Bounding a single reading at the m log m scale, uniformly over the
visited blocks, would supply the square-root log-squared estimate.
The local bound is an open sufficient condition.
-/

public section

namespace PrimeGeometry.Layers

open Real

/-- Only the actual block starts need to be tested. -/
theorem RH_of_neighbour_blocks {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m : ℕ, 2 ≤ m → ∀ i : ℕ,
      2 * (15 * overlapLevel m * 2^i) ≤ m →
        |blockReading m (15 * overlapLevel m * 2^i)| ≤ C * (m * log (m:ℝ))) :
    RiemannHypothesis := by
  apply neighbourTest_iff_RH.mp
  refine ⟨2*C, by positivity, fun m hm => ?_⟩
  exact fullBlocks_dyadic_bound m _ hm (by unfold overlapLevel; omega)
    (blockReading m) hC (h m hm)

end PrimeGeometry.Layers
