import GrowthBase

/-!
# Attaining the largest possible number of strict drops

Start with the k columns k,k-1,...,1. Put every remaining box in the
first column. Every column still ends strictly above the next, so each
contributes one to the degree. Admissibility supplies an actual label
with positive multiplicity, then the counting theorem supplies a word.
-/

namespace PrimeGeometry.Layers

private def stairs : Nat → List Nat
  | 0 => []
  | k+1 => (k+1) :: stairs k

private theorem stairs_sum (k : Nat) : 2*(stairs k).sum = k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stairs, List.sum_cons]
    grind

private theorem stairs_first (k : Nat) : (stairs k).headD 0 = k := by
  cases k <;> rfl

private theorem taller {k h : Nat} (p : Partition (stairs k)) (lt : k < h) :
    Partition (h :: stairs k) := by
  refine ⟨?_, List.pairwise_cons.mpr ⟨?_,p.2⟩⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · exact p.1 _ hmem
  · intro x hx
    have bound := p.le_head x hx
    rw [stairs_first] at bound
    omega

private theorem stairs_partition (k : Nat) : Partition (stairs k) := by
  induction k with
  | zero => exact ⟨by simp [stairs], .nil⟩
  | succ k ih => exact taller ih (Nat.lt_succ_self k)

private theorem degree_step {k h : Nat} {a : Label} (lt : k < h)
    (base : ∀ t : Label, columns t = stairs k → degree t = k)
    (cols : columns a = h :: stairs k) : degree a = k+1 := by
  obtain _|⟨⟨H,d⟩,t⟩ := a
  · contradiction
  change H :: columns t = _ at cols
  obtain ⟨rfl,eq⟩ := List.cons.inj cols
  rw [degree,base t eq,top,eq,stairs_first,ite_eq_left lt]

private theorem degree_stairs (k : Nat) (a : Label) (cols : columns a = stairs k) :
    degree a = k := by
  induction k generalizing a with
  | zero => cases a <;> first | rfl | contradiction
  | succ k ih => exact degree_step (Nat.lt_succ_self k) ih cols

/-- A positive family attains the triangular threshold at every width
    at least twice the budget, including the all-zero family. -/
theorem high_degree (n b k : Nat) (hn : 0 < n) (large : 2*b ≤ n)
    (lo : k*(k+1) ≤ 2*b) (hi : 2*b < (k+1)*(k+2)) :
    ∃ a : Label, Valid n a ∧ (columns a).sum = b ∧ degree a = k ∧
      0 < (census n a).cycles := by
  cases k with
  | zero =>
    have bz : b = 0 := by omega
    exact ⟨[], hn, bz.symm, rfl, Nat.zero_lt_one⟩
  | succ k =>
    rw [← stairs_sum, stairs, List.sum_cons] at lo
    let h := b - (stairs k).sum
    have lt : k < h := by unfold h; omega
    have sum : (h :: stairs k).sum = b := by
      rw [List.sum_cons]
      unfold h
      omega
    obtain ⟨a,valid,cols,pos⟩ := (admissible n (h :: stairs k)).mpr
      ⟨taller (stairs_partition k) lt, by rw [sum, List.length_cons]; omega⟩
    exact ⟨a,valid,by rw [cols,sum],degree_step lt (degree_stairs k) cols,pos⟩

/-- Realize the predicted first return as the period of a legal word
    under the original turn map. -/
theorem label_witness (n : Nat) (a : Label) (ha : Valid n a)
    (pos : 0 < (census n a).cycles) :
    ∃ w ∈ Examples.starts n (columns a).sum,
      Exact (columns a).sum (turnPeriod n (census n a)) w := by
  have c := family_count n a ha
  obtain ⟨qs,_,len,mem⟩ := c.phases
  have nonempty : 0 < qs.length := by rw [len]; exact Nat.mul_pos pos c.pos
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil qs (List.length_pos_iff.mp nonempty)
  have pr := c.profile q ((mem q).mp hq)
  refine ⟨q.1,(Examples.mem_starts _ _ _).mpr ⟨pr.width, ?_⟩,
    profile_exact c.width c.pos pr⟩
  rw [← pr.funds]
  exact Nat.le_add_right _ _

end PrimeGeometry.Layers
