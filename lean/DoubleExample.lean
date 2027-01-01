import SquareOffsets

/-!
# Two primes distinguish a single split at 252 twos

The comparison is over the 100 unordered pairs of positive raises
with one positive repeat at height 21 and surplus 21. All divisors
come from the original offsets and the full omission products.
-/

namespace PrimeGeometry.Squares.DoubleExample

abbrev Split := Nat × Nat

def width := 2320723323423534803333591786517719908334

def choices : List Split :=
  (List.range' 1 10).flatMap fun a => (List.range' a (21-2*a)).map fun b => (a,b)

/-- Every positive split, writing the smaller raise first. -/
theorem mem_choices {a b : Nat} :
    (a,b) ∈ choices ↔ 0 < a ∧ a ≤ b ∧ a+b ≤ 20 := by
  constructor
  · intro mem
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    rw [List.mem_range'_1] at hx hy
    change (x,y) = (a,b) at eq
    simp only [Prod.mk.injEq] at eq
    omega
  · rintro ⟨pos,le,fit⟩
    exact List.mem_flatMap.mpr ⟨a,List.mem_range'_1.mpr (by omega),
      List.mem_map.mpr ⟨b,List.mem_range'_1.mpr (by omega),rfl⟩⟩

/-- Omit the first factor, or two neighbours weighted by the size gap. -/
def divisor (s : Split) : Nat :=
  let h := [s.1,s.2]
  let v := [21-s.1-s.2]
  let terms := (List.range 22).map fun i => width - offset 21 h v i
  let products := (List.range 21).map fun i =>
    (size 21 h i - size 21 h (i+1)) *
      (terms.take i).prod * (terms.drop (i+2)).prod
  products.foldl Nat.gcd terms.tail.prod

def bucket (g : Nat) := choices.filter fun s => Nat.gcd (divisor s) 35 == g

set_option maxRecDepth 8000
set_option maxHeartbeats 12000000

theorem target :
    (rows 21 [5,11] [5]).sum = 252 ∧ width % 35 = 19 ∧
    divisor (5,11) = 4096 ∧ Nat.gcd (divisor (5,11)) 35 = 1 ∧
    divisor (5,14) = 140800 := by decide +kernel

/-- Both selected primes divide 66 divisors. Another 25 have only
    the factor 5, eight only the factor 7, and one has neither. -/
theorem census :
    choices.length = 100 ∧ choices.Nodup ∧
    (bucket 35).length = 66 ∧ (bucket 5).length = 25 ∧
    (bucket 7).length = 8 ∧ bucket 1 = [(5,11)] := by decide +kernel

theorem unique {a b : Nat} (pos : 0 < a) (le : a ≤ b) (fit : a+b ≤ 20) :
    Nat.gcd (divisor (a,b)) 35 = 1 ↔ a = 5 ∧ b = 11 := by
  have mem := mem_choices.mpr ⟨pos,le,fit⟩
  have eq : (a,b) ∈ bucket 1 ↔ Nat.gcd (divisor (a,b)) 35 = 1 := by
    simp [bucket, mem]
  rw [← eq, census.2.2.2.2.2]
  simp

/-- The strict minimum is 4,096, with 140,800 attained at (5,14)
    as the next smallest divisor among these splits. -/
theorem next_divisor {a b : Nat} (pos : 0 < a) (le : a ≤ b) (fit : a+b ≤ 20)
    (other : (a,b) ≠ (5,11)) :
    divisor (5,11) < divisor (5,14) ∧ divisor (5,14) ≤ divisor (a,b) := by
  have all : choices.all (fun s => s == (5,11) || 140800 ≤ divisor s) = true := by
    decide +kernel
  have test := List.all_eq_true.mp all (a,b) (mem_choices.mpr ⟨pos,le,fit⟩)
  rw [target.2.2.1, target.2.2.2.2]
  exact ⟨by decide, by simpa [other] using test⟩

end PrimeGeometry.Squares.DoubleExample
