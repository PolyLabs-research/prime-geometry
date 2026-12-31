import QuasiPeriod

/-!
# Two cubic families at budget seven

The column lists correspond respectively to rows 4+2+1 and 3+2+1+1.
We use n+1 in the second gcd since it agrees with n-7 modulo four.
-/

namespace PrimeGeometry.Layers

def csA : List Nat := [3,2,1,1]
def csB : List Nat := [4,2,1]
def numA (n : Nat) := n^3 + 2*n + 80 - 9*n^2
def numB (n : Nat) := n^3 + 31*n + 110 - 14*n^2
def denA (n : Nat) := Nat.gcd (n * Nat.gcd n 10) (2*n+80)
def denB (n : Nat) := Nat.gcd (n+1) 4 * Nat.gcd n 110

end PrimeGeometry.Layers
