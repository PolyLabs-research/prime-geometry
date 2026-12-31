import GrowthBase

/-!
# What the scale counts

The base queue blocks once per period. An inserted pair always succeeds
on both visits, and every survivor retains its block status. The number
of blocks therefore grows by the number of shorter periods needed to
complete one joint period of the shorter queue and the gap pattern.
-/

namespace PrimeGeometry.Layers
open PrimeGeometry.Stride PrimeGeometry.Patterns

/-- A blocked visit finds a zero at the front and no free two. -/
def blockBit (q : Q) := if front q = false ∧ q.2 = 0 then 1 else 0

private theorem free_segment (q : Q) (k : Nat)
    (h : ∀ i, i < k → ¬ Block (run step i q)) :
    total step blockBit k q = 0 := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    have first : ¬ Block q := h 0 (Nat.zero_lt_succ k)
    unfold Block at first
    have rest := ih (step q) (fun i hi => h (i+1) (Nat.succ_lt_succ hi))
    rw [total,rest,blockBit,ite_eq_right first,Nat.zero_add]

/-- A segment measured in whole groups contains exactly the blocks of
    the corresponding shorter visits. -/
theorem blocks_at_clock (p : Phase) (hp : Fits p) (k : Nat) :
    total step blockBit (clock p k) (expand p) = total step blockBit k p.1 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    obtain ⟨ends,_,inside⟩ := one_group p hp
    have rest := free_segment (step (expand p)) (2 * inserts p)
      (fun i hi => inside (i+1) (Nat.zero_lt_succ i) (Nat.succ_lt_succ hi))
    have first : blockBit (expand p) = blockBit p.1 := by
      simp only [blockBit,expanded_front p hp]
      rfl
    rw [clock_next,total_add,ends,ih _ hp.next,total,rest,first,Nat.add_zero,total]
    rfl

/-- At every phase of a blocked family, the scale is the number of
    blocked visits during one least visit period. -/
theorem scale_blocks (n : Nat) (a : Label) (ha : Valid n a) (q : Q) (hq : Family n a q) :
    total step blockBit (census n a).period q = scale n a := by
  induction a generalizing n q with
  | nil =>
    rw [Family] at hq
    subst q
    cases n <;> rfl
  | cons x a ih =>
    obtain ⟨H,d⟩ := x
    obtain ⟨high,_,ord,dv,v⟩ := ha
    rw [Family] at hq
    obtain ⟨p,fp,pm,t,rfl⟩ := hq
    let h := n+1-2*H
    let L := (census h a).period
    let P := Nat.lcm L d
    have c := family_count h a v
    have pr := c.profile _ fp
    have hd := Nat.pos_of_dvd_of_pos dv c.width
    obtain ⟨len,sum,per⟩ := (mem_exactPatterns _ _ _ _ hd).mp pm
    have fit : Fits p := by
      refine ⟨pr.width ▸ c.width,pr.width.trans len.symm,?_⟩
      rw [sum,pr.level]
      omega
    have shorter : run step L p.1 = p.1 := (pr.period L).mpr (Nat.dvd_refl L)
    have gaps : run rot P p.2 = p.2 := (per P).mpr (Nat.dvd_lcm_right L d)
    have sync := (phase_period p L d pr.period per P).mpr (Nat.dvd_refl P)
    have closed := (traverse p fit P).1
    rw [sync] at closed
    have count := insert_total p L P (len ▸ c.width) c.pos
      (Nat.dvd_lcm_left L d) shorter gaps
    rw [show total step edge L p.1 = (census h a).descents from pr.edges, sum,len] at count
    have time : (census n ((H,d) :: a)).period = clock p P := by
      rw [clock,count,census]
      rfl
    have repeatCount := total_repeat step blockBit shorter (P/L)
    rw [Nat.div_mul_cancel (Nat.dvd_lcm_left L d : L ∣ P), ih h v _ fp] at repeatCount
    rw [time,total_shift _ _ closed t,blocks_at_clock p fit,repeatCount,Nat.mul_comm]
    rfl

end PrimeGeometry.Layers
