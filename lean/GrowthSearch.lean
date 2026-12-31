import GrowthFull
import Growth

/-!
# Maximizing over partitions

At width at least twice the budget every partition is admissible and
every start belongs to a blocked family. For each column partition, the
full spacing label attains a multiple of all the other turn periods.
This reduces the maximum over legal words to one value per partition.
-/

namespace PrimeGeometry.Layers

/-- A bound on all full spacing labels, attained by one of them,
    certifies the true maximum under the original turn map. -/
theorem search_longest (n b T : Nat) (hn : 0 < n) (hb : 2*b ≤ n)
    (bound : ∀ cs : List Nat, Partition cs → cs.sum = b →
      turnPeriod n (census n (fullLabel n cs)) ≤ T)
    (hit : ∃ cs : List Nat, Partition cs ∧ cs.sum = b ∧
      turnPeriod n (census n (fullLabel n cs)) = T) :
    Longest n b T := by
  constructor
  · obtain ⟨cs,part,sum,eq⟩ := hit
    have room : 2*cs.sum < n + cs.length := by
      cases cs with
      | nil => simpa using hn
      | cons x xs => rw [sum,List.length_cons]; omega
    obtain ⟨a,valid,cols,pos⟩ := (admissible n cs).mpr ⟨part,room⟩
    obtain ⟨vf,cf,pf,_⟩ := full_max n a valid pos
    have witness := label_witness _ _ vf pf
    rw [cf,cols,sum,eq] at witness
    exact witness
  · rintro t ⟨w,hw,exactT⟩
    have blocked : w ∈ blockedStarts n b := by
      apply List.mem_filter.mpr
      refine ⟨hw,?_⟩
      cases h : hasBlock b w with
      | true => rfl
      | false =>
        have e : w ∈ unblockedStarts n b := List.mem_filter.mpr ⟨hw,by simp [h]⟩
        rw [no_unblocked n b hn hb] at e
        contradiction
    obtain ⟨a,valid,sum,f⟩ := blocked_label n b hn w blocked
    obtain ⟨rs,_,len,_,cover,_⟩ := visit_multiplicity n a valid
    obtain ⟨r,hr,_⟩ := cover _ f
    have pos : 0 < (census n a).cycles := len ▸ List.length_pos_of_mem hr
    obtain ⟨vf,_,pf,dv⟩ := full_max n a valid pos
    obtain ⟨_,_,period⟩ := label_witness _ _ vf pf
    rw [exact_unique exactT (family_word ((mem_labels n b a).mpr ⟨valid,sum⟩) f).2]
    exact Nat.le_trans (Nat.le_of_dvd period.1 dv) (bound _ valid.partition_widths.1 sum)

end PrimeGeometry.Layers
