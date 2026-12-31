import Growth

/-!
# Six twos before the staircase fits

At widths six through nine, the 3 + 2 + 1 family is absent. We check
attainment of the candidate maximum and bound every contributing label.
-/

namespace PrimeGeometry.Layers

/-- Any return longer than T would need a matching label with nonzero
    multiplicity, since complementary cycles have period two. -/
private theorem check_longest (n b T : Nat) (hn : 0 < n) (ht : 2 ≤ T)
    (hit : 0 < spectrum n b T)
    (bound : (labels n b).all (fun a =>
      (census n a).cycles == 0 || turnPeriod n (census n a) ≤ T) = true) :
    Longest n b T := by
  have nonempty : 0 < (returning n b T).length := by
    rw [spectrum_size n b T hn]
    exact Nat.mul_pos hit (by omega)
  obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos nonempty
  refine ⟨⟨w,(mem_returning _ _ _ _).mp hw⟩,?_⟩
  rintro t ⟨v,hv⟩
  apply Nat.le_of_not_gt
  intro later
  have empty : ((matching n b t).map fun a => turnCycles n (census n a)) =
      (matching n b t).map (fun _ => 0) := by
    apply List.map_congr_left
    intro a ha
    obtain ⟨mem,eq⟩ := List.mem_filter.mp ha
    have h := List.all_eq_true.mp bound a mem
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h eq
    rw [turnCycles, h.resolve_right (by omega), Nat.zero_mul]
  have pos := List.length_pos_of_mem ((mem_returning n b t v).mpr hv)
  rw [spectrum_size n b t hn, spectrum, empty, List.map_const', List.sum_replicate_nat,
    ite_eq_right (show t ≠ 2 by omega)] at pos
  simp at pos

set_option maxRecDepth 32768 in
theorem six_small :
    Longest 6 6 2 ∧ Longest 7 6 13 ∧ Longest 8 6 73 ∧ Longest 9 6 64 := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply check_longest <;> decide +kernel

end PrimeGeometry.Layers
