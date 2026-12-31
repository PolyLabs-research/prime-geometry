import GrowthPartitions
import GrowthSearch
import GrowthMultiplicity

/-!
# The maximum at 100 pairs and 18 twos

The 385 column partitions suffice. We compute one period per partition
and compare every other one with the winner. None of the computations
below traces the billion successive turns.
-/

namespace PrimeGeometry.Layers

private def candidate (cs : List Nat) :=
  turnPeriod 100 (census 100 (fullLabel 100 cs))

/-- Column heights of the rows 7+5+3+2+1. -/
def winningColumns : List Nat := [5,4,3,2,2,1,1]

theorem winning_rows : conjugate [7,5,3,2,1] = winningColumns := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private theorem compare_all :
    (partitions 18 18).all (fun cs => cs == winningColumns || candidate cs < 1190030047)
      = true := by decide +kernel

private theorem comparison (cs : List Nat) (p : Partition cs) (sum : cs.sum = 18) :
    cs = winningColumns ∨ candidate cs < 1190030047 := by
  have cap : cs.headD 0 ≤ 18 := by
    cases cs <;> simp at sum ⊢ <;> omega
  have h := List.all_eq_true.mp compare_all cs ((mem_partitions _ _ _).mpr ⟨p,sum,cap⟩)
  simpa using h

theorem billion_longest : Longest 100 18 1190030047 := by
  have win : candidate winningColumns = 1190030047 := by decide +kernel
  refine search_longest _ _ _ (by decide) (by decide) ?_
    ⟨winningColumns,by simp [Partition,winningColumns],rfl,win⟩
  intro cs p sum
  change candidate cs ≤ _
  rcases comparison cs p sum with rfl | h
  · exact Nat.le_of_eq win
  · exact Nat.le_of_lt h

/-- The four cycles from this partition account for all turns at
    the maximum. Each column drop here is either zero or one. -/
theorem billion_multiplicity : spectrum 100 18 1190030047 = 4 := by
  have unique : ∀ cs : List Nat, Partition cs → cs.sum = 18 →
      1190030047 ≤ candidate cs → cs = winningColumns := by
    intro cs p sum lower
    exact (comparison cs p sum).resolve_right (Nat.not_lt_of_ge lower)
  rw [unique_max_count 100 18 1190030047 winningColumns (by decide) (by decide)
    (by decide) billion_longest unique (by simp [winningColumns,simpleDrops])]
  decide +kernel

/-- The number of distinct legal starting words with that first return. -/
theorem billion_starts : (returning 100 18 1190030047).length = 4760120188 := by
  rw [spectrum_size _ _ _ (by decide),billion_multiplicity]

end PrimeGeometry.Layers
