import Billion

/-!
# A concrete start of maximum period at 100 pairs

Reconstruct the shorter queues from the inside out. At each step
concentrate all extra insertions in the first gap. Membership in
the resulting family certifies the exact period of this particular
word under the original turn rule.
-/

namespace PrimeGeometry.Layers

/-- The high positions of the published start, numbered from one. -/
def billionStart : Examples.Word :=
  let high : List Nat := [2,4,5,8,9,10,14,15,16,17,18,24,25,26,27,28,29,30]
  (List.range 100).map fun i => high.contains (i+1)

/-- Verify the 100 bits and free supply against the reconstruction,
    then obtain the least period from the family theorem. -/
theorem billion_word :
    billionStart ∈ Examples.starts 100 18 ∧ Exact 18 1190030047 billionStart := by
  have valid : Valid 100 (fullLabel 100 winningColumns) := by
    simp +decide [winningColumns,fullLabel,Valid]
  have label : fullLabel 100 winningColumns ∈ labels 100 18 :=
    (mem_labels _ _ _).mpr ⟨valid,by decide +kernel⟩
  have bits : fullQueue 100 winningColumns = initQueue 18 billionStart := by
    decide +kernel
  have period : turnPeriod 100 (census 100 (fullLabel 100 winningColumns)) =
      1190030047 := by decide +kernel
  have fam := fullQueue_family _ _ valid
  rw [bits] at fam
  obtain ⟨blocked,exactT⟩ := family_word label fam
  rw [period] at exactT
  exact ⟨(List.mem_filter.mp blocked).1,exactT⟩

end PrimeGeometry.Layers
