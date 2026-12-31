import GrowthUpper
import GrowthScale

/-!
# An integer recurrence before removing common divisors

A layer with extra marks uses h times the previous period in the
recurrence below. Each actual joint period divides this choice. Both
the visit period and the descent count acquire the same multiplier.
-/

namespace PrimeGeometry.Layers
open PrimeGeometry.Patterns

def raw (n : Nat) : List Nat → Nat × Nat
  | [] => (1,0)
  | H :: cs =>
    let h := n+1-2*H
    let (L,R) := raw h cs
    let M := H - cs.headD 0
    let z := if M = 0 then 1 else h
    let I := z*R + M*L
    (z*L + 2*I, I)

/-- A nonempty pattern uses a divisor of h. The empty marking uses
    period one, so its joint period is the shorter period itself. -/
private theorem multiplier (h M d : Nat) (s : Stats) (hh : 0 < h) (dv : d ∣ h)
    (hp : 0 < s.period) (pos : 0 < (restore h M d s).cycles) :
    let z := if M = 0 then 1 else h
    let P := Nat.lcm s.period d
    ∃ q, 0 < q ∧ q*P = z*s.period ∧ q*(P/s.period) = z ∧ q*(P*M/h) = M*s.period := by
  dsimp only
  by_cases zero : M = 0
  · subst M
    have count : 0 < indexedCount h 0 d :=
      Nat.pos_of_mul_pos_left (Nat.pos_of_div_pos (Nat.pos_of_mul_pos_left pos))
    rw [zero_gap_period h d hh dv count]
    exact ⟨1, by simp [Nat.div_self hp]⟩
  simp only [zero, ↓reduceIte]
  let P := Nat.lcm s.period d
  have mult : P ∣ h*s.period :=
    Nat.lcm_dvd (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right_of_dvd dv _)
  obtain ⟨q,eq⟩ := mult
  have main : q*P = h*s.period := by rw [Nat.mul_comm,← eq]
  have qp : 0 < q := Nat.pos_of_mul_pos_right (main.symm ▸ Nat.mul_pos hh hp : 0 < q*P)
  refine ⟨q,qp,main,?_,?_⟩
  · rw [← Nat.mul_div_assoc _ (Nat.dvd_lcm_left _ _),main,Nat.mul_div_cancel _ hp]
  · rw [← Nat.mul_div_assoc _ (marks_div h M d s hh dv pos),← Nat.mul_assoc,main,
      Nat.mul_assoc, Nat.mul_div_cancel_left _ hh,Nat.mul_comm]

/-- The recurrence on column heights gives an integer multiple of the
    actual pair of statistics for every realized spacing label. -/
theorem raw_multiple (n : Nat) (a : Label) (ha : Valid n a)
    (pos : 0 < (census n a).cycles) :
    ∃ c : Nat, 0 < c ∧ (raw n (columns a)).1 = c * (census n a).period ∧
      (raw n (columns a)).2 = c * (census n a).descents := by
  induction a generalizing n with
  | nil => exact ⟨1,Nat.zero_lt_one,rfl,rfl⟩
  | cons p a ih =>
    obtain ⟨H,d⟩ := p
    obtain ⟨_,room,_,dv,tail⟩ := ha
    let h := n+1-2*H
    let s := census h a
    let M := H-top a
    let z := if M = 0 then 1 else h
    let P := Nat.lcm s.period d
    obtain ⟨c,hc,len,des⟩ := ih h tail (shorter_cycles n H d a pos)
    rw [census] at pos
    obtain ⟨q,hq,main,one,two⟩ :=
      multiplier h M d s (Nat.sub_pos_of_lt room) dv (census_pos h a tail) pos
    have scaled : z*(raw h (columns a)).1 = (c*q)*P := by
      rw [len,Nat.mul_assoc c,main,Nat.mul_left_comm]
    have marks : z*(raw h (columns a)).2 + M*(raw h (columns a)).1 =
        (c*q) * (restore h M d s).descents := by
      rw [des,len, Nat.mul_left_comm z c, Nat.mul_left_comm M c, ← Nat.mul_add]
      change c*(z*s.descents + M*s.period) = (c*q)*(P/s.period*s.descents + P*M/h)
      rw [Nat.mul_assoc c, Nat.mul_add q, ← Nat.mul_assoc q,one,two]
    refine ⟨c*q,Nat.mul_pos hc hq,?_,?_⟩
    · rw [census]
      change z*(raw h (columns a)).1 +
        2*(z*(raw h (columns a)).2 + M*(raw h (columns a)).1) =
        (c*q)*(P + 2*(restore h M d s).descents)
      rw [marks,scaled,Nat.mul_add (c*q),Nat.mul_left_comm 2]
    · exact marks

/-- The same bound applies to the first return measured in full turns. -/
theorem raw_upper (n : Nat) (a : Label) (ha : Valid n a)
    (pos : 0 < (census n a).cycles) :
    turnPeriod n (census n a) ≤ (raw n (columns a)).1 := by
  obtain ⟨_,hc,eq,_⟩ := raw_multiple n a ha pos
  rw [eq]
  exact Nat.le_trans (Nat.div_le_self _ _) (Nat.le_mul_of_pos_left _ hc)

end PrimeGeometry.Layers
