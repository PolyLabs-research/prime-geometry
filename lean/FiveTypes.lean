import GrowthPartitions
import ThreeTypes

/-!
# A five-type list strictly beats every four-type list

At height 9 with surplus 9, enumerate the two decreasing cost lists
using the partition generator. Compute the divisor from the gcd of
the omission products, as in DisplacedExample.lean. The results here
concern these divisors at two widths. The application to the eventual
winning formula uses the periodicity and comparison arguments separately.
-/

namespace PrimeGeometry.Squares.FiveTypes

open PrimeGeometry.Layers

abbrev Costs := List Nat × List Nat

def choices (r : Nat) : List Costs := (List.range (r+1)).flatMap fun i =>
  (partitions i i).flatMap fun h => (partitions (r-i) (r-i)).map fun v => (h,v)

theorem mem_choices {r : Nat} {h v : List Nat} :
    (h,v) ∈ choices r ↔ Partition h ∧ Partition v ∧ h.sum + v.sum = r := by
  constructor
  · intro mem
    obtain ⟨i,hi,left⟩ := List.mem_flatMap.mp mem
    obtain ⟨a,ha,right⟩ := List.mem_flatMap.mp left
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp right
    cases eq
    obtain ⟨pa,sa,_⟩ := (mem_partitions _ _ _).mp ha
    obtain ⟨pd,sd,_⟩ := (mem_partitions _ _ _).mp hd
    have le : i ≤ r := Nat.le_of_lt_succ (List.mem_range.mp hi)
    exact ⟨pa,pd,by omega⟩
  · rintro ⟨ph,pv,sum⟩
    have head (l : List Nat) : l.headD 0 ≤ l.sum := by cases l <;> simp
    refine List.mem_flatMap.mpr ⟨h.sum,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_flatMap.mpr ⟨h,(mem_partitions _ _ _).mpr ⟨ph,rfl,head h⟩,?_⟩
    rw [show r-h.sum = v.sum by omega]
    exact List.mem_map.mpr ⟨v,(mem_partitions _ _ _).mpr ⟨pv,rfl,head v⟩,rfl⟩

def first : Costs := ([3,2,1], [2,1])
def second : Costs := ([2,1], [3,2,1])
def units : Costs := ([1,1,1,1], [1,1,1,1,1])
def types (c : Costs) := ThreeTypes.types c.1 c.2

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem below {r : Nat} (small : r < 9) {c : Costs} (mem : c ∈ choices r) :
    types c ≤ 4 := by
  have all : ((List.range 9).flatMap choices).all (fun d => types d ≤ 4) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all c
    (List.mem_flatMap.mpr ⟨r,List.mem_range.mpr small,mem⟩))

theorem census :
    (choices 9).length = 300 ∧
    (choices 9).filter (fun c => 4 < types c) = [second, first] ∧
    types first = 5 ∧ types second = 5 ∧ types units = 2 ∧ units ∈ choices 9 := by
  decide +kernel

theorem budget54 {c : Costs} (mem : c ∈ choices 9) :
    (rows 9 c.1 c.2).sum = 54 := by
  have sum := (mem_choices.mp mem).2.2
  have eq := budget (k := 9) (h := c.1) (v := c.2) (by omega)
  omega

def offsets (c : Costs) := (List.range 10).map (offset 9 c.1 c.2)

/-- Omit the first factor, or two adjacent factors weighted by the size gap.
    Both widths below exceed every offset. -/
def divisor (n : Nat) (c : Costs) : Nat :=
  let terms := (offsets c).map fun x => n-x
  let products := (List.range 9).map fun i =>
    (size 9 c.1 i - size 9 c.1 (i+1)) *
      (terms.take i).prod * (terms.drop (i+2)).prod
  products.foldl Nat.gcd terms.tail.prod

/-- A strict minimum and the exact minimum after the four-type restriction. -/
def minimum (n : Nat) (winner : Costs) (d retained : Nat) : Prop :=
  winner ∈ choices 9 ∧ types winner = 5 ∧ divisor n winner = d ∧
  d < retained ∧ divisor n units = retained ∧
  (∀ c ∈ choices 9, c ≠ winner → retained ≤ divisor n c) ∧
  (∀ c ∈ choices 9, types c ≤ 4 → retained ≤ divisor n c)

private def bound (n : Nat) (winner : Costs) (d : Nat) : Bool :=
  (choices 9).all fun c => c == winner || d ≤ divisor n c

private theorem from_bound {n d retained : Nat} {winner : Costs}
    (mem : winner ∈ choices 9) (five : types winner = 5)
    (win : divisor n winner = d) (lt : d < retained)
    (other : divisor n units = retained) (check : bound n winner retained = true) :
    minimum n winner d retained := by
  have all (c : Costs) (hc : c ∈ choices 9) (ne : c ≠ winner) : retained ≤ divisor n c := by
    have test := List.all_eq_true.mp check c hc
    simpa [ne] using test
  refine ⟨mem,five,win,lt,other,all,?_⟩
  intro c hc few
  exact all c hc (by intro eq; rw [eq] at few; omega)

theorem first_minimum : minimum 149 first 12 16 := by
  apply from_bound <;> decide +kernel

theorem second_minimum : minimum 256 second 32 48 := by
  apply from_bound <;> decide +kernel

end PrimeGeometry.Squares.FiveTypes
