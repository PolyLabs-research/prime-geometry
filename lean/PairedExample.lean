import SquareOffsets

/-!
# Three prime tests for two raises and two repeats at 252 twos

The split (a,b,d,e) uses the raises a ≤ b and repeats d ≥ e.
We compare the full omission products for all 330 splits,
using the offsets of the actual partitions.
-/

namespace PrimeGeometry.Squares.PairedExample

abbrev Split := Nat × Nat × Nat × Nat

def width := 10378333534658905022540816384705243043476

def choices : List Split :=
  (List.range' 1 9).flatMap fun a =>
    (List.range' a (20-2*a)).flatMap fun b =>
      (List.range' 1 ((21-a-b)/2)).map fun e => (a,b,21-a-b-e,e)

/-- Each ordered pair of cost lists occurs with exactly the stated constraints. -/
theorem mem_choices {a b d e : Nat} :
    (a,b,d,e) ∈ choices ↔ 0 < a ∧ a ≤ b ∧ 0 < e ∧ e ≤ d ∧ a+b+d+e = 21 := by
  constructor
  · intro mem
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨y,hy,h'⟩ := List.mem_flatMap.mp h
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp h'
    rw [List.mem_range'_1] at hx hy hz
    change (x,y,21-x-y-z,z) = (a,b,d,e) at eq
    simp only [Prod.mk.injEq] at eq
    omega
  · rintro ⟨pos,le,pos',le',fit⟩
    exact List.mem_flatMap.mpr ⟨a,List.mem_range'_1.mpr (by omega),
      List.mem_flatMap.mpr ⟨b,List.mem_range'_1.mpr (by omega),
        List.mem_map.mpr ⟨e,List.mem_range'_1.mpr (by omega), by
          change (a,b,21-a-b-e,e) = (a,b,d,e)
          rw [show 21-a-b-e = d by omega]⟩⟩⟩

/-- Distinct loop indices give distinct quadruples. -/
theorem choices_nodup : choices.Nodup := by
  unfold choices List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro b _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (List.nodup_range' 1)
      intro x y h
      exact fun eq => h (congrArg (fun s : Split => s.2.2.2) eq)
    · apply List.Pairwise.imp _ (List.nodup_range' 1)
      intro b c h x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact fun eq => h (congrArg (fun s : Split => s.2.1) eq)
  · apply List.Pairwise.imp _ (List.nodup_range' 1)
    intro a a' h x hx y hy
    obtain ⟨_,_,hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,hy'⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx'
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy'
    exact fun eq => h (congrArg Prod.fst eq)

/-- Use the proved offset identity to avoid summing 23 row lengths at every step. -/
def terms (s : Split) : List Nat :=
  let h := [s.1,s.2.1]
  let v := [s.2.2.1,s.2.2.2]
  (List.range 22).map fun i =>
    width - (21^2 + 2*v.sum + upper i h - i^2 - lower 21 i v)

theorem terms_eq {a b d e : Nat} (fit : a+b+d+e = 21) :
    terms (a,b,d,e) =
      (List.range 22).map fun i => width - offset 21 [a,b] [d,e] i := by
  apply List.map_congr_left
  intro i hi
  have h := offset_identity (k := 21) (i := i) (h := [a,b]) (v := [d,e])
    (by simp; omega) (by rw [List.mem_range] at hi; omega)
  change width - (21^2 + 2*[d,e].sum + upper i [a,b] - i^2 - lower 21 i [d,e]) =
    width - offset 21 [a,b] [d,e] i
  rw [← h]
  omega

/-- Omit the first factor, or two neighbours weighted by the size gap. -/
def divisor (s : Split) : Nat :=
  let h := [s.1,s.2.1]
  let terms := terms s
  let products := (List.range 21).map fun i =>
    (size 21 h i - size 21 h (i+1)) *
      (terms.take i).prod * (terms.drop (i+2)).prod
  products.foldl Nat.gcd terms.tail.prod

def survivors (m : Nat) := choices.filter fun s => Nat.gcd (divisor s) m == 1

set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

theorem target :
    (rows 21 [5,5] [6,5]).sum = 252 ∧ width % 665 = 411 ∧
    divisor (5,5,6,5) = 16384 ∧ divisor (5,5,7,4) = 1146880 := by
  decide +kernel

/-- The successive tests keep 30, then 5, then just the target. -/
theorem census :
    choices.length = 330 ∧ choices.Nodup ∧
    (survivors 5).length = 30 ∧ (survivors 35).length = 5 ∧
    survivors 665 = [(5,5,6,5)] := by
  refine ⟨by decide +kernel, choices_nodup, ?_⟩
  decide +kernel

theorem unique {a b d e : Nat} (pos : 0 < a) (le : a ≤ b)
    (pos' : 0 < e) (le' : e ≤ d) (fit : a+b+d+e = 21) :
    Nat.gcd (divisor (a,b,d,e)) 665 = 1 ↔ a = 5 ∧ b = 5 ∧ d = 6 ∧ e = 5 := by
  have mem := mem_choices.mpr ⟨pos,le,pos',le',fit⟩
  have eq : (a,b,d,e) ∈ survivors 665 ↔ Nat.gcd (divisor (a,b,d,e)) 665 = 1 := by
    simp [survivors, mem]
  rw [← eq, census.2.2.2.2]
  simp

/-- The next smallest divisor is attained by changing the repeats to 7 and 4. -/
theorem next_divisor {a b d e : Nat} (pos : 0 < a) (le : a ≤ b)
    (pos' : 0 < e) (le' : e ≤ d) (fit : a+b+d+e = 21)
    (other : (a,b,d,e) ≠ (5,5,6,5)) :
    divisor (5,5,6,5) < divisor (5,5,7,4) ∧ divisor (5,5,7,4) ≤ divisor (a,b,d,e) := by
  have all : choices.all (fun s => s == (5,5,6,5) || 1146880 ≤ divisor s) = true := by
    decide +kernel
  have test := List.all_eq_true.mp all (a,b,d,e) (mem_choices.mpr ⟨pos,le,pos',le',fit⟩)
  rw [target.2.2.1, target.2.2.2]
  exact ⟨by decide, by simpa [other] using test⟩

end PrimeGeometry.Squares.PairedExample
