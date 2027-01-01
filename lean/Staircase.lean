module

namespace PrimeGeometry.Layers

/-- An empty lcm is one. At i the non-adjacent indices run from
    zero to i-2 inclusive. -/
@[expose] public def stairPeriod (k : Nat) : Nat :=
  ((List.range (k+1)).flatMap fun i =>
    (List.range (i-1)).map fun j => i^2 - j^2).foldl Nat.lcm 1

end PrimeGeometry.Layers
