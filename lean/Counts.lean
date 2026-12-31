import Std

/-!
# Do the family sizes add up to the total number of legal starts?

These proofs check the algebra **assuming the family counts in the notes**.
They do not prove the orbit classifications, disjointness, or the counts
themselves. For budget b the right side is b! times the sum of the
binomial coefficients from weight 0 through weight b. We expand those
coefficients as falling products, clearing all denominators.

The polynomial identities hold over the integers. Their counting
interpretations use the lower bounds on n indicated below.
-/

namespace PrimeGeometry.Counts

/-- THREE-TWOS.md, n ≥ 3. A is the separated ring, n+3 the single run,
    and L the circuit through the second position. Multiply by 6. -/
theorem three_total (n : Int) :
    let sixA := (n+1) * (n-3) * (n-4)
    let L := n * (n-1) - 4
    sixA + 6 * (n+3) + 6 * L =
      6 * (1+n) + 3 * n * (n-1) + n * (n-1) * (n-2) := by
  dsimp only
  grind

/-- FOUR-TWOS.md, n ≥ 5. A, B and C are the three kinds of ring.
    D and E have minima of one and two separated marks. Multiply by 24. -/
theorem four_total (n : Int) :
    let a24 := (n+1) * (n-4) * (n-5) * (n-6)
    let r := n+2
    let twiceB := r * (r-7)
    let C := n+4
    let D := n^2 - 5
    let M := n^2 - 3*n - 6
    let twiceE := (n-4) * M
    a24 + 12 * twiceB + 24 * C + 24 * D + 12 * twiceE =
      24 * (1+n) + 12 * n * (n-1) + 4 * n * (n-1) * (n-2) +
      n * (n-1) * (n-2) * (n-3) := by
  dsimp only
  grind

/-- FIVE-TWOS.md, n ≥ 7. In order of minimum weight, the seven terms
    are the single run, S, D, the two-mark and three-mark terms using
    M and P, the separated triples G and the isolated ring A.
    Multiply by 120. Here sixG clears both binomial denominators in G. -/
theorem five_total (n : Int) :
    let S := n^2 + n - 6
    let D := n^2 - 3*n - 14
    let M := n^2 - 2*n - 7
    let P := n^2 - 3*n - 8
    let sixG := (n+2) * (n-4) * (n-5) * (n-6) - 3 * n * (n-5) * (n-6)
    let a120 := (n+1) * (n-5) * (n-6) * (n-7) * (n-8)
    120 * (n+5) + 120 * S + 120 * D + 60 * (n-4) * M + 60 * (n-7) * P +
      20 * sixG + a120 =
      120 * (1+n) + 60 * n * (n-1) + 20 * n * (n-1) * (n-2) +
      5 * n * (n-1) * (n-2) * (n-3) + n * (n-1) * (n-2) * (n-3) * (n-4) := by
  dsimp only
  grind

end PrimeGeometry.Counts
