import GrowthFull

/-!
# Enumerating the column partitions

To maximize a period we only need the column lists. Choose each next
height between one and the lesser of the preceding height and the
remaining budget. The empty sequence spends budget zero.
-/

namespace PrimeGeometry.Layers

def partitions (b bound : Nat) : List (List Nat) :=
  match b with
  | 0 => [[]]
  | k+1 =>
    (List.range (min (k+1) bound)).flatMap fun i =>
      (partitions (k-i) (i+1)).map ((i+1) :: ·)
termination_by b
decreasing_by omega

/-- Each partition occurs only once. Different branches have different
    first heights, and within one branch the tails are distinct. -/
theorem partitions_nodup (b bound : Nat) : (partitions b bound).Nodup := by
  induction b using Nat.strongRecOn generalizing bound with
  | ind b ih =>
    cases b with
    | zero => simp [partitions]
    | succ k =>
      rw [partitions]
      refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
      · intro i _
        exact List.Pairwise.map _ (by simp) (ih (k-i) (by omega) (i+1))
      · refine List.Pairwise.imp ?_ List.nodup_range
        intro i j ne x hx y hy
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
        simp [ne]

private theorem partition_cons (x : Nat) (xs : List Nat) :
    Partition (x::xs) ↔ 0 < x ∧ Partition xs ∧ xs.headD 0 ≤ x := by
  constructor
  · rintro ⟨pos,ord⟩
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
    refine ⟨pos _ (.head _),⟨fun y hy => pos y (.tail _ hy),rest⟩,?_⟩
    cases xs with
    | nil => exact Nat.zero_le x
    | cons y ys => exact first _ (.head _)
  · rintro ⟨hx,p,le⟩
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_,p.2⟩⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact hx
      · exact p.1 _ h
    · exact fun y hy => Nat.le_trans (p.le_head _ hy) le

theorem mem_partitions (b bound : Nat) (cs : List Nat) :
    cs ∈ partitions b bound ↔ Partition cs ∧ cs.sum = b ∧ cs.headD 0 ≤ bound := by
  induction b using Nat.strongRecOn generalizing bound cs with
  | ind b ih =>
    cases b with
    | zero =>
      cases cs with
      | nil => simp [partitions, Partition]
      | cons x xs =>
        simp only [partitions,List.mem_singleton,partition_cons,List.sum_cons,List.headD_cons]
        simp; omega
    | succ k =>
      rw [partitions]
      simp only [List.mem_flatMap,List.mem_range,List.mem_map, Nat.lt_min]
      constructor
      · rintro ⟨i, ⟨lt,hi⟩, xs, hxs, rfl⟩
        obtain ⟨p,sum,le⟩ := (ih (k-i) (by omega) _ _).mp hxs
        exact ⟨(partition_cons _ _).mpr ⟨by omega,p,le⟩,
          by rw [List.sum_cons,sum]; omega,hi⟩
      · rintro ⟨p,sum,le⟩
        cases cs with
        | nil => contradiction
        | cons x xs =>
          obtain ⟨pos,tail,cap⟩ := (partition_cons x xs).mp p
          obtain _|i := x
          · contradiction
          rw [List.sum_cons] at sum
          exact ⟨i,⟨by omega,le⟩,xs,(ih (k-i) (by omega) _ _).mpr ⟨tail,by omega,cap⟩,rfl⟩

theorem eighteen_partitions : (partitions 18 18).length = 385 := by decide +kernel

end PrimeGeometry.Layers
