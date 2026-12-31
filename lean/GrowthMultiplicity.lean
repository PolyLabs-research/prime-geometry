import GrowthFull
import GrowthStair
import Growth

/-!
# Multiplicity when a single partition wins

If the winning partition has no repeated parts, each of its gap
patterns has either one extra mark or none. The forced periods leave
a single contributing label in the entire spectrum at the maximum.
-/

namespace PrimeGeometry.Layers

private theorem single_sum {α : Type} {x : α} {xs : List α} (f : α → Nat)
    (nd : xs.Nodup) (mem : x ∈ xs) (only : ∀ y ∈ xs, 0 < f y → y = x) :
    (xs.map f).sum = f x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    by_cases eq : y = x
    · subst y
      have zero : ys.map f = List.replicate ys.length 0 := by
        apply List.map_eq_replicate_iff.mpr
        intro z hz
        exact Nat.eq_zero_of_not_pos fun pos =>
          out ((only z (.tail _ hz) pos) ▸ hz)
      rw [zero,List.sum_replicate_nat,Nat.mul_zero,Nat.add_zero]
    · have zero := Nat.eq_zero_of_not_pos fun pos => eq (only y (.head _) pos)
      rw [zero,Nat.zero_add]
      exact ih tail ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
        (fun z hz => only z (.tail _ hz))

/-- For a unique maximizing column partition with drops of at most
    one, the full label gives the entire multiplicity at the maximum. -/
theorem unique_max_count (n b T : Nat) (cs : List Nat) (hn : 0 < n) (hb : 2*b ≤ n)
    (ht : 2 < T) (best : Longest n b T)
    (unique : ∀ xs : List Nat, Partition xs → xs.sum = b →
      T ≤ turnPeriod n (census n (fullLabel n xs)) → xs = cs)
    (simple : simpleDrops cs) :
    spectrum n b T = turnCycles n (census n (fullLabel n cs)) := by
  have forced (a : Label) (ha : a ∈ matching n b T) (pos : 0 < (census n a).cycles) :
      a = fullLabel n cs := by
    obtain ⟨mem,eq⟩ := List.mem_filter.mp ha
    obtain ⟨valid,sum⟩ := (mem_labels n b a).mp mem
    obtain ⟨vf,_,_,dv⟩ := full_max n a valid pos
    have period := Nat.div_gcd_pos_of_pos_right n (census_pos n _ vf)
    have eqT : turnPeriod n (census n a) = T := beq_iff_eq.mp eq
    have cols := unique _ valid.partition_widths.1 sum
      (eqT ▸ Nat.le_of_dvd period dv)
    rw [← cols]
    exact fullLabel_forced valid pos (cols ▸ simple)
  obtain ⟨w,hw,per⟩ := best.1
  have blocked : w ∈ blockedStarts n b := by
    apply List.mem_filter.mpr
    refine ⟨hw,?_⟩
    cases h : hasBlock b w with
    | true => rfl
    | false =>
      have e : w ∈ unblockedStarts n b := List.mem_filter.mpr ⟨hw,by simp [h]⟩
      rw [no_unblocked n b hn hb] at e
      contradiction
  obtain ⟨a,valid,sum,fa⟩ := blocked_label n b hn w blocked
  obtain ⟨rs,_,len,_,cover,_⟩ := visit_multiplicity n a valid
  obtain ⟨r,hr,_⟩ := cover _ fa
  have pos : 0 < (census n a).cycles := len ▸ List.length_pos_of_mem hr
  have mem := (mem_labels n b a).mpr ⟨valid,sum⟩
  have hit : a ∈ matching n b T :=
    List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr (exact_unique (family_word mem fa).2 per)⟩
  have winner : fullLabel n cs ∈ matching n b T := (forced a hit pos) ▸ hit
  rw [spectrum,ite_eq_right (Nat.ne_of_gt ht),Nat.add_zero]
  exact single_sum _ (List.Pairwise.filter _ (labels_nodup _ _)) winner
    (fun y hy p => forced y hy (Nat.pos_of_mul_pos_right p))

end PrimeGeometry.Layers
