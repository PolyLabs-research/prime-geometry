import Families

/-!
# Enumerating labels at a fixed width and budget

Choose the outer column height H, then a divisor of the remaining width.
A tail has budget b-H and must have no column taller than H. Labels with
zero predicted cycles are included, so no tests use the predicted count.
-/

namespace PrimeGeometry.Layers

private def spacings (h : Nat) :=
  (List.range (h+1)).filter fun d => 0 < d ∧ d ∣ h

private theorem mem_spacings (d h : Nat) :
    d ∈ spacings h ↔ 0 < h ∧ d ∣ h := by
  simp only [spacings, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨lt, pos, div⟩ => ⟨by omega, div⟩, fun ⟨pos, div⟩ =>
    ⟨Nat.lt_succ_of_le (Nat.le_of_dvd pos div), Nat.pos_of_dvd_of_pos div pos, div⟩⟩

/-- For fixed H the spacing d and tail determine the label uniquely. -/
private def extend (H h : Nat) (tails : List Label) : List Label :=
  let ts := tails.filter fun a => top a ≤ H
  (spacings h).flatMap fun d => ts.map ((H,d) :: ·)

private theorem extend_nodup (H h : Nat) (ts : List Label) (ht : ts.Nodup) :
    (extend H h ts).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun d _ => ?_, ?_⟩
  · exact List.Pairwise.map _ (by simp) (List.Pairwise.filter _ ht)
  · have nd : (spacings h).Nodup := List.Pairwise.filter _ List.nodup_range
    refine List.Pairwise.imp ?_ nd
    intro d e ne x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    simp [ne]

def labels (n b : Nat) : List Label :=
  match b with
  | 0 => if 0 < n then [[]] else []
  | k+1 =>
    (List.range (min (k+1) (n/2))).flatMap fun i =>
      let H := i+1
      let h := n+1-2*H
      extend H h (labels h (k-i))
termination_by b
decreasing_by omega

theorem labels_nodup (n b : Nat) : (labels n b).Nodup := by
  induction b using Nat.strongRecOn generalizing n with
  | ind b ih =>
    cases b with
    | zero => rw [labels]; split <;> simp
    | succ k =>
      rw [labels]
      refine List.pairwise_flatMap.mpr ⟨fun i _ => extend_nodup _ _ _ (ih _ (by omega) _), ?_⟩
      refine List.Pairwise.imp ?_ List.nodup_range
      intro i j ne x hx y hy
      obtain ⟨d, _, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨e, _, hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      simp [ne]

theorem mem_labels (n b : Nat) (a : Label) :
    a ∈ labels n b ↔ Valid n a ∧ (columns a).sum = b := by
  induction b using Nat.strongRecOn generalizing n a with
  | ind b ih =>
    cases b with
    | zero =>
      rw [labels]
      obtain _|⟨⟨H,d⟩,a⟩ := a <;> split <;> simp [Valid, columns] <;> omega
    | succ k =>
      rw [labels]
      simp only [List.mem_flatMap, List.mem_range, extend, mem_spacings,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨i, lt, d, ⟨pos, div⟩, a, ⟨ha, le⟩, rfl⟩
        obtain ⟨valid, sum⟩ := (ih (k-i) (by omega) _ _).mp ha
        rw [Valid]
        refine ⟨⟨by omega, by omega, le, div, valid⟩, ?_⟩
        change (i+1) + (columns a).sum = k+1
        omega
      · rintro ⟨valid, sum⟩
        obtain _|⟨⟨H,d⟩,a⟩ := a
        · simp [columns] at sum
        obtain ⟨pos, lt, le, div, v⟩ := valid
        change H + (columns a).sum = k+1 at sum
        obtain _|i := H
        · contradiction
        exact ⟨i, by omega, d, ⟨by omega, div⟩, a,
          ⟨(ih (k-i) (by omega) _ _).mpr ⟨v, by omega⟩, le⟩, rfl⟩

end PrimeGeometry.Layers
