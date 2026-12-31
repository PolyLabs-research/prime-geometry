import Displaced

/-!
# The displaced run at nineteen twos

Direct check of the gcd formula at the two widths of the published
witness, over the twenty pairs of cost lists totalling four. The link
to the full partition problem and the local-period search is separate.
-/

namespace PrimeGeometry.Squares.Nineteen

abbrev Costs := List Nat × List Nat

def lists : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => [[1]]
  | 2 => [[2], [1,1]]
  | 3 => [[3], [2,1], [1,1,1]]
  | 4 => [[4], [3,1], [2,2], [2,1,1], [1,1,1,1]]
  | _ => []

def choices : List Costs := (List.range 5).flatMap fun i =>
  (lists i).flatMap fun h => (lists (4-i)).map fun v => (h,v)

def offsets (c : Costs) := (List.range 6).map (offset 5 c.1 c.2)

/-- Omit the first factor, or two adjacent factors weighted by the size gap. -/
def divisor (n : Nat) (c : Costs) : Nat :=
  let terms := (offsets c).map fun x => n-x
  let products := (List.range 5).map fun i =>
    (size 5 c.1 i - size 5 c.1 (i+1)) *
      (terms.take i).prod * (terms.drop (i+2)).prod
  products.foldl Nat.gcd terms.tail.prod

def wins (n : Nat) (c : Costs) (value : Nat) : Bool :=
  choices.contains c && divisor n c == value &&
    choices.all fun b => b == c || value < divisor n b

def width := 39818072000957250
def combined := 166786103592108000

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem shifted_five :
    offsets ([],[4]) = [33,32,27,20,11,0] ∧
    ((List.range 5).map fun i => offset 5 [] [4] (i+1) + (i+2)^2) =
      [36,36,36,36,36] := by decide +kernel

theorem changing_minimum :
    choices.length = 20 ∧
    wins width ([],[4]) 1980 = true ∧
    wins (width + combined/11) ([1],[2,1]) 2640 = true ∧
    divisor (width + combined/11) ([],[4]) = 21780 := by decide +kernel

end PrimeGeometry.Squares.Nineteen
