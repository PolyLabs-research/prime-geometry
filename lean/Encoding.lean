import Elimination

/-!
# Expanding the gaps of a shorter queue

The bit z just emitted by the front is the right neighbour of the last gap.
A descent forces one 10 in addition to the chosen number of extras.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Elimination

def peak (x y : Bool) : Nat := if x && !y then 1 else 0

def weave (z : Bool) : List Bool → List Nat → List Bool
  | x :: xs, a :: ms => x :: (blocks true false (a + peak x (xs.headD z)) ++ weave z xs ms)
  | _, _ => []

def peaks (z : Bool) : List Bool → Nat
  | [] => 0
  | x :: xs => peak x (xs.headD z) + peaks z xs

end PrimeGeometry.Layers
