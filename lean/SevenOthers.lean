import SevenDefs
import GrowthSearch
import GrowthPartitions

/-!
# The other partitions at seven twos

Only two of the fifteen column partitions have three drops. The sharp
period bound controls the other thirteen. At width twenty, a quadratic
family still exceeds both cubic periods.
-/

namespace PrimeGeometry.Layers

private theorem seven_mem (cs : List Nat) (p : Partition cs) (sum : cs.sum = 7) :
    cs ∈ partitions 7 7 := by
  have cap : cs.headD 0 ≤ 7 := by cases cs <;> simp at sum ⊢ <;> omega
  exact (mem_partitions _ _ _).mpr ⟨p,sum,cap⟩

private theorem same_degree (n m : Nat) (cs : List Nat) :
    degree (fullLabel n cs) = degree (fullLabel m cs) := by
  induction cs generalizing n m with
  | nil => rfl
  | cons H cs ih =>
    simp only [fullLabel,degree,top,full_columns]
    rw [ih _ (m+1-2*H)]

private theorem seven_check :
    (partitions 7 7).all (fun cs => cs == csA || cs == csB ||
      (degree (fullLabel 20 cs) ≤ 2 && cs.length ≤ 7)) = true := by decide +kernel

/-- The remaining families have at most quadratic growth. -/
theorem seven_others (n : Nat) (cs : List Nat) (p : Partition cs) (sum : cs.sum = 7)
    (hn : 21 ≤ n) (a : cs ≠ csA) (b : cs ≠ csB) : fullPeriod n cs ≤ n^2 + 7*n := by
  have h := List.all_eq_true.mp seven_check cs (seven_mem cs p sum)
  have bounds : degree (fullLabel 20 cs) ≤ 2 ∧ cs.length ≤ 7 := by simpa [a,b] using h
  have deg : degree (fullLabel n cs) ≤ 2 := by rw [same_degree n 20]; exact bounds.1
  have len : (fullLabel n cs).length ≤ 7 := by
    have eq := congrArg List.length (full_columns n cs)
    simpa only [columns,List.length_map] using
      (Nat.le_trans (Nat.le_of_eq eq) bounds.2)
  obtain ⟨r,v,e,pos⟩ := (admissible n cs).mpr ⟨p,by omega⟩
  obtain ⟨vf,_,pf,_⟩ := full_max n r v pos
  rw [e] at vf pf
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  refine Nat.le_trans (sharp_period n _ vf pf) ?_
  calc
    _ ≤ (n+7) * n^2 := Nat.mul_le_mul (Nat.add_le_add_left len n)
      (Nat.pow_le_pow_right (by omega) deg)
    _ = n * (n^2 + 7*n) := by grind

/-- At width twenty the partition with columns 3,1,1,1,1 wins. -/
theorem seven_last :
    Longest 20 7 391 ∧ fullPeriod 20 csA = 113 ∧ fullPeriod 20 csB = 313 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  have bound : (partitions 7 7).all (fun cs => fullPeriod 20 cs ≤ 391) = true :=
    by decide +kernel
  refine search_longest 20 7 391 (by decide) (by decide) ?_
    ⟨[3,1,1,1,1],by simp [Partition],rfl,by decide +kernel⟩
  intro cs p sum
  exact of_decide_eq_true (List.all_eq_true.mp bound cs (seven_mem cs p sum))

end PrimeGeometry.Layers
