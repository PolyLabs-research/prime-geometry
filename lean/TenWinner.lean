import TenForms
import TenPeriod
import GrowthSearch
import GrowthPartitions

/-!
# The final upset at ten twos

Only the staircase 4+3+2+1 has four distinct part sizes. Its quartic
exceeds a common cubic bound for the other 41 candidates at all but
four widths from 1,441 onwards. At those four widths compare the
periods individually. A different partition wins at 1,440.
-/

namespace PrimeGeometry.Layers

private theorem ten_mem (cs : List Nat) (p : Partition cs) (sum : cs.sum = 10) :
    cs ∈ partitions 10 10 := by
  have cap : cs.headD 0 ≤ 10 := by cases cs <;> simp at sum ⊢ <;> omega
  exact (mem_partitions _ _ _).mpr ⟨p,sum,cap⟩

private theorem full_degree (n m : Nat) (cs : List Nat) :
    degree (fullLabel n cs) = degree (fullLabel m cs) := by
  induction cs generalizing n m with
  | nil => rfl
  | cons H cs ih =>
    simp only [fullLabel,degree,top,full_columns]
    rw [ih _ (m+1-2*H)]

private theorem ten_check :
    (partitions 10 10).all (fun cs => cs == [4,3,2,1] ||
      (degree (fullLabel 40 cs) ≤ 3 && cs.length ≤ 10)) = true := by decide +kernel

private theorem ten_others (n : Nat) (hn : 40 ≤ n) (cs : List Nat)
    (part : Partition cs) (sum : cs.sum = 10) (other : cs ≠ [4,3,2,1]) :
    fullPeriod n cs ≤ (n+10)*n^2 := by
  have h := List.all_eq_true.mp ten_check cs (ten_mem cs part sum)
  have bounds : degree (fullLabel 40 cs) ≤ 3 ∧ cs.length ≤ 10 := by simpa [other] using h
  obtain ⟨a,v,e,pos⟩ := (admissible n cs).mpr ⟨part,by omega⟩
  obtain ⟨vf,_,pf,_⟩ := full_max n a v pos
  rw [e] at vf pf
  have len := congrArg List.length (full_columns n cs)
  simp only [columns,List.length_map] at len
  have upper := sharp_period n _ vf pf
  rw [full_degree n 40, len] at upper
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  refine Nat.le_trans upper ?_
  rw [Nat.mul_left_comm, Nat.mul_comm n (n^2), ← Nat.pow_succ]
  exact Nat.mul_le_mul (Nat.add_le_add_left bounds.2 n) (Nat.pow_le_pow_right (by omega) bounds.1)

private def closeWidths : List Nat := [1600,2160,2320,2880]

/- A denominator at most 2880 gives the tail estimate. The bounded
    interval only requires evaluating the staircase formula. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem ten_dominates (n : Nat) (hn : 1441 ≤ n) (skip : n ∉ closeWidths) :
    (n+10)*n^2 < fullPeriod n [4,3,2,1] := by
  apply Nat.lt_of_mul_lt_mul_left (a := tenDiv n)
  rw [ten_form n (by omega)]
  by_cases large : 2920 ≤ n
  · have den := Nat.le_of_dvd (by decide) (tenDiv_dvd n (by omega))
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ den) ?_
    unfold tenNum
    rw [Nat.lt_sub_iff_add_lt]
    obtain ⟨x,rfl⟩ : ∃ x, n = x+2920 := ⟨n-2920, by omega⟩
    grind
  · have finite : ∀ i : Fin 1479, let m := i.val + 1441
        m ∉ closeWidths → tenDiv m * ((m+10)*m^2) < tenNum m := by decide +kernel
    have h := finite ⟨n-1441,by omega⟩
    dsimp only at h
    rw [Nat.sub_add_cancel hn] at h
    exact h skip

/-- Direct comparisons when the common cubic bound is too large. -/
private theorem ten_close (n : Nat) (hn : n ∈ closeWidths) (cs : List Nat)
    (p : Partition cs) (sum : cs.sum = 10) (other : cs ≠ [4,3,2,1]) :
    fullPeriod n cs < fullPeriod n [4,3,2,1] := by
  have check : closeWidths.all (fun m => (partitions 10 10).all (fun ys =>
    ys == [4,3,2,1] || fullPeriod m ys < fullPeriod m [4,3,2,1])) = true := by decide +kernel
  have test := List.all_eq_true.mp check n hn
  simpa [other] using List.all_eq_true.mp test cs (ten_mem cs p sum)

/-- From 1,441 pairs onward every other partition has a shorter period. -/
theorem ten_winner (n : Nat) (hn : 1441 ≤ n) (cs : List Nat)
    (p : Partition cs) (sum : cs.sum = 10) (other : cs ≠ [4,3,2,1]) :
    fullPeriod n cs < fullPeriod n [4,3,2,1] := by
  by_cases small : n ∈ closeWidths
  · exact ten_close n small cs p sum other
  exact Nat.lt_of_le_of_lt (ten_others n (by omega) cs p sum other) (ten_dominates n hn small)

/-- The exact maximum under the original turn rule from 1,441 onwards. -/
theorem ten_longest (n : Nat) (hn : 1441 ≤ n) :
    Longest n 10 (fullPeriod n [4,3,2,1]) := by
  refine search_longest _ _ _ (by omega) (by omega) ?_
    ⟨[4,3,2,1],by simp [Partition],rfl,rfl⟩
  intro cs p sum
  by_cases eq : cs = [4,3,2,1]
  · rw [eq]; exact Nat.le_refl _
  exact Nat.le_of_lt (ten_winner n hn cs p sum eq)

/-- At width 1,440 the winning rows are 6+3+1. -/
theorem ten_last :
    Longest 1440 10 1482614717 ∧ fullPeriod 1440 [4,3,2,1] = 1462070053 := by
  refine ⟨?_,by decide +kernel⟩
  have bound : (partitions 10 10).all (fun cs => fullPeriod 1440 cs ≤ 1482614717) = true :=
    by decide +kernel
  refine search_longest 1440 10 1482614717 (by decide) (by decide) ?_
    ⟨[3,2,2,1,1,1],by simp [Partition],rfl,by decide +kernel⟩
  intro cs p sum
  exact of_decide_eq_true (List.all_eq_true.mp bound cs (ten_mem cs p sum))

theorem ten_eventual :
    ∃ N : Nat, ∀ n, N ≤ n → Longest n 10 (fullPeriod n [4,3,2,1]) :=
  ⟨1441,ten_longest⟩

end PrimeGeometry.Layers
