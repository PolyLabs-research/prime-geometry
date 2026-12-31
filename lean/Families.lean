import Totals

/-!
# Labelling blocked cycles

A label is an outside-in list of (deletion height, least gap period).
The count at a label refers to visit cycles. This representation keeps
different labels distinct even when their period calculations coincide.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Patterns PrimeGeometry.Stride

abbrev Label := List (Nat × Nat)

def columns (a : Label) := a.map Prod.fst
def top (a : Label) := (columns a).headD 0

/-- A label can have zero multiplicity if its requested gap period
    cannot occur for the given number of extras. -/
def Valid (n : Nat) : Label → Prop
  | [] => 0 < n
  | (H,d) :: a =>
    0 < H ∧ 2*H < n+1 ∧ top a ≤ H ∧ d ∣ n+1-2*H ∧ Valid (n+1-2*H) a

structure Stats where
  period : Nat
  descents : Nat
  cycles : Nat
  deriving Repr, DecidableEq

def restore (h M d : Nat) (s : Stats) : Stats :=
  let P := Nat.lcm s.period d
  let I := P / s.period * s.descents + P * M / h
  let copies := s.period * indexedCount h M d / P
  ⟨P + 2*I, I, s.cycles * copies⟩

/-- The numerical algorithm uses only the width and label. -/
def census (n : Nat) : Label → Stats
  | [] => ⟨1,0,1⟩
  | (H,d) :: a =>
    let h := n+1-2*H
    restore h (H - top a) d (census h a)

/-- The semantic family uses actual queues, insertions, and visits.
    It makes no reference to a predicted period or cycle count. -/
def Family (n : Nat) : Label → Q → Prop
  | [], q => q = (List.replicate n false, 0)
  | (H,d) :: a, q =>
    let h := n+1-2*H
    ∃ p : Phase, Family h a p.1 ∧ p.2 ∈ exactPatterns h (H - top a) d ∧
      ∃ t, run step t (expand p) = q

/-- Properties shared by every phase of the specified visit cycles. -/
structure Profile (n b H : Nat) (s : Stats) (q : Q) : Prop where
  width : q.1.length = n
  funds : budget q = b
  level : height q = H
  block : ∃ i, Block (run step i q)
  period : ∀ k, run step k q = q ↔ s.period ∣ k
  edges : total step edge s.period q = s.descents

/-- An exhaustive collection of phases with the stated common profile. -/
structure Counted (n b H : Nat) (s : Stats) (F : Q → Prop) : Prop where
  width : 0 < n
  pos : 0 < s.period
  closed : ∀ q, F q → F (step q)
  profile : ∀ q, F q → Profile n b H s q
  phases : ∃ xs : List Q, xs.Nodup ∧ xs.length = s.cycles * s.period ∧
    ∀ x, x ∈ xs ↔ F x

end PrimeGeometry.Layers
