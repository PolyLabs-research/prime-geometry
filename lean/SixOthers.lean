import GrowthRaw

/-!
# The other nine column lists at budget six

The longest raw period among these columns occurs at [3,1,1,1].
This gives a common upper bound before the stride reduction, valid
for every choice of spacing periods.
-/

namespace PrimeGeometry.Layers

/-- The sum bounds the number of positive columns by six. For each
    possible length, sort order leaves only the partitions listed below
    and the two excluded in the hypotheses. -/
private theorem others (cs : List Nat) (hp : Partition cs) (sum : cs.sum = 6)
    (hs : cs ≠ [3,2,1]) (hr : cs ≠ [2,1,1,1,1]) :
    cs = [6] ∨ cs = [5,1] ∨ cs = [4,2] ∨ cs = [4,1,1] ∨ cs = [3,3] ∨
    cs = [3,1,1,1] ∨ cs = [2,2,2] ∨ cs = [2,2,1,1] ∨ cs = [1,1,1,1,1,1] := by
  rcases cs with _|⟨x,_|⟨y,_|⟨z,_|⟨u,_|⟨v,_|⟨w,_|⟨a,cs⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [Partition] at hp sum hs hr ⊢ <;> omega

theorem others_bound (n : Nat) (a : Label) (hn : 10 ≤ n) (ha : Valid n a)
    (pos : 0 < (census n a).cycles) (sum : (columns a).sum = 6)
    (hs : columns a ≠ [3,2,1]) (hr : columns a ≠ [2,1,1,1,1]) :
    turnPeriod n (census n a) ≤ n*(n-1)-8 := by
  refine Nat.le_trans (raw_upper _ _ ha pos) ?_
  have part := ha.partition_widths.1
  obtain ⟨m,rfl⟩ : ∃ m, n = m+10 := ⟨n-10, by omega⟩
  rcases others _ part sum hs hr with h|h|h|h|h|h|h|h|h <;>
    rw [h] <;> simp [raw] <;> grind

end PrimeGeometry.Layers
