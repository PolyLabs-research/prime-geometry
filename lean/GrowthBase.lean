import Spectrum

/-!
# Growth at a fixed budget

The degree counts the drops between consecutive column heights, taking
the final height to be zero. Only these layers have extra pairs. The
scale accumulates the number of shorter periods required at each lift.
-/

namespace PrimeGeometry.Layers

def degree : Label → Nat
  | [] => 0
  | (H,_) :: a => degree a + (if top a < H then 1 else 0)

def scale (n : Nat) : Label → Nat
  | [] => 1
  | (H,d) :: a =>
    let h := n+1-2*H
    let L := (census h a).period
    scale h a * (Nat.lcm L d / L)

end PrimeGeometry.Layers
