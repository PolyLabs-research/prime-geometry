import SquareOffsets

/-!
# Two mirror pairs at the end of the row of height 18

At 189 twos the cut b stands for one raise b and one repeat 18-b.
Compute the gcd directly on these seventeen positive splits. The
comparison with other leading partitions is separate.
-/

namespace PrimeGeometry.Squares.MixedExample

def width := 149826367704096962041731198043184299807584366365337674

def x (b : Nat) := offset 18 [b] [18-b]

/-- Omit the first factor, or two neighbours weighted by the size gap. -/
def divisor (b : Nat) : Nat :=
  let terms := (List.range 19).map fun i => width - x b i
  let products := (List.range 18).map fun i =>
    (size 18 [b] i - size 18 [b] (i+1)) *
      (terms.take i).prod * (terms.drop (i+2)).prod
  products.foldl Nat.gcd terms.tail.prod

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- At the central cut each selected prime hits exactly one position. -/
theorem target :
    (rows 18 [9] [9]).sum = 189 ∧
    (List.range 19).filter (fun i => x 9 i % 11 == width % 11) = [2] ∧
    (List.range 19).filter (fun i => x 9 i % 23 == width % 23) = [13] ∧
    divisor 9 = 92160 ∧ ¬11 ∣ divisor 9 ∧ ¬23 ∣ divisor 9 := by
  decide +kernel

/-- Every earlier cut has the two reflected hits at 8 and 13 modulo 23. -/
theorem earlier {b : Nat} (lo : 0 < b) (hi : b < 9) :
    x b 8 % 23 = width % 23 ∧ x b 13 % 23 = width % 23 ∧
    23 ∣ divisor b ∧ 12165120 ≤ divisor b := by
  have all : (List.range' 1 8).all (fun j => decide
      (x j 8 % 23 = width % 23 ∧ x j 13 % 23 = width % 23 ∧
       23 ∣ divisor j ∧ 12165120 ≤ divisor j)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all b (List.mem_range'_1.mpr (by omega)))

/-- Every later cut has the two reflected hits at 2 and 9 modulo 11. -/
theorem later {b : Nat} (lo : 9 < b) (hi : b < 18) :
    x b 2 % 11 = width % 11 ∧ x b 9 % 11 = width % 11 ∧
    11 ∣ divisor b ∧ 12165120 ≤ divisor b := by
  have all : (List.range' 10 8).all (fun j => decide
      (x j 2 % 11 = width % 11 ∧ x j 9 % 11 = width % 11 ∧
       11 ∣ divisor j ∧ 12165120 ≤ divisor j)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all b (List.mem_range'_1.mpr (by omega)))

/-- Cut 10 attains the exact next divisor among the other 16 splits. -/
theorem next_divisor :
    divisor 10 = 12165120 ∧
    ∀ b, 0 < b → b < 18 → b ≠ 9 → divisor 9 < divisor 10 ∧ divisor 10 ≤ divisor b := by
  have ten : divisor 10 = 12165120 := by decide +kernel
  refine ⟨ten, ?_⟩
  intro b lo hi ne
  have nine := target.2.2.2.1
  by_cases lt : b < 9
  · have bound := (earlier lo lt).2.2.2
    omega
  · have bound := (later (b := b) (by omega) hi).2.2.2
    omega

end PrimeGeometry.Squares.MixedExample
