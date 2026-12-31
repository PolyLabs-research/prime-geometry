import GrowthFull

/-!
# The staircase and the five-plus-one rival

These two partitions of six have no repeated parts. Every layer
therefore has either zero or one extra insertion. In each case the
spacing period is uniquely determined by the columns and width.
-/

namespace PrimeGeometry.Layers
open PrimeGeometry.Patterns

/-- One mark can only return after a complete rotation. -/
theorem one_gap_period (h d : Nat) (hh : 0 < h) (div : d ∣ h)
    (pos : 0 < indexedCount h 1 d) : d = h := by
  rw [indexedCount_eq _ _ _ hh div] at pos
  obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
  obtain ⟨len,sum,per⟩ := (mem_exactPatterns _ _ _ _ (Nat.pos_of_dvd_of_pos div hh)).mp hm
  have eq := extra_total_mul m d ((per d).mpr (Nat.dvd_refl _))
  rw [len,sum,Nat.mul_one] at eq
  apply Nat.dvd_antisymm div
  rw [← eq]
  exact Nat.dvd_mul_left _ _

/-- Column lists with at most one extra mark at every layer. -/
def simpleDrops : List Nat → Prop
  | [] => True
  | H :: hs => H - hs.headD 0 ≤ 1 ∧ simpleDrops hs

/-- Every positive label with these columns must have full spacing. -/
theorem fullLabel_forced {n : Nat} {a : Label} (ha : Valid n a)
    (pos : 0 < (census n a).cycles) (simple : simpleDrops (columns a)) :
    a = fullLabel n (columns a) := by
  induction a generalizing n with
  | nil => rfl
  | cons p a ih =>
    obtain ⟨H,d⟩ := p
    let h := n+1-2*H
    obtain ⟨_,room,_,div,valid⟩ := ha
    have hh : 0 < h := Nat.sub_pos_of_lt room
    change H - top a ≤ 1 ∧ simpleDrops (columns a) at simple
    let s := census h a
    change 0 < s.cycles * (s.period * indexedCount h (H - top a) d / Nat.lcm s.period d) at pos
    have copies := Nat.pos_of_mul_pos_left pos
    have count := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le copies (Nat.div_le_self _ _))
    have space : d = if top a < H then h else 1 := by
      split
      · rw [show H - top a = 1 by omega] at count
        exact one_gap_period h d hh div count
      · rw [show H - top a = 0 by omega] at count
        exact zero_gap_period h d hh div count
    exact congr (congrArg List.cons (congrArg (Prod.mk H) space))
      (ih valid (Nat.pos_of_mul_pos_right pos) simple.2)

theorem stair_forced {n : Nat} {a : Label} (hn : 10 ≤ n) (ha : Valid n a)
    (pos : 0 < (census n a).cycles) (hc : columns a = [3,2,1]) :
    a = [(3,n-5),(2,n-8),(1,n-9)] := by
  rw [fullLabel_forced ha pos (by rw [hc]; simp [simpleDrops]),hc]
  simp [fullLabel]
  omega

theorem rival_forced {n : Nat} {a : Label} (hn : 10 ≤ n) (ha : Valid n a)
    (pos : 0 < (census n a).cycles) (hc : columns a = [2,1,1,1,1]) :
    a = [(2,n-3),(1,1),(1,1),(1,1),(1,n-7)] := by
  rw [fullLabel_forced ha pos (by rw [hc]; simp [simpleDrops]),hc]
  simp [fullLabel]
  omega

theorem stair_exists (n : Nat) (hn : 10 ≤ n) :
    ∃ w ∈ Examples.starts n 6, Exact 6 (turnPeriod n (census n [(3,n-5),(2,n-8),(1,n-9)])) w := by
  obtain ⟨a,ha,hc,pos⟩ := (admissible n [3,2,1]).mpr
    ⟨by simp [Partition,List.pairwise_cons],by simp; omega⟩
  have e := label_witness n a ha pos
  rw [hc,stair_forced hn ha pos hc] at e
  exact e

theorem rival_exists (n : Nat) (hn : 10 ≤ n) :
    ∃ w ∈ Examples.starts n 6,
      Exact 6 (turnPeriod n (census n [(2,n-3),(1,1),(1,1),(1,1),(1,n-7)])) w := by
  obtain ⟨a,ha,hc,pos⟩ := (admissible n [2,1,1,1,1]).mpr
    ⟨by simp [Partition,List.pairwise_cons],by simp; omega⟩
  have e := label_witness n a ha pos
  rw [hc,rival_forced hn ha pos hc] at e
  exact e

end PrimeGeometry.Layers
