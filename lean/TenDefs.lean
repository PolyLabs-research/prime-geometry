import QuasiPeriod

/-!
# The staircase at ten twos

There are five offsets, 16, 15, 12, 7 and 0. Omit two adjacent
widths at a time and take the gcd of the four remaining products.
-/

namespace PrimeGeometry.Layers

def tenNum (n : Nat) := n^4 + 253*n^2 - (30*n^3 + 212*n + 2880)

def tenDiv (n : Nat) :=
  Nat.gcd (n*(n-7)*(n-12)) (Nat.gcd (n*(n-7)*(n-16))
    (Nat.gcd (n*(n-15)*(n-16)) ((n-12)*(n-15)*(n-16))))

end PrimeGeometry.Layers
