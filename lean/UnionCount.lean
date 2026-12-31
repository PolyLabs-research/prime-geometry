import Std

/-!
# Counting a disjoint union of indexed families

One list describes the whole set. Each family has an independent count
and a witness listing its members exactly once.
-/

namespace PrimeGeometry.Layers

theorem union_count {α β : Type} (xs : List α) (idx : List β)
    (F : β → α → Prop) (count : β → Nat)
    (nx : xs.Nodup) (ni : idx.Nodup)
    (each : ∀ i ∈ idx, ∃ ys : List α, ys.Nodup ∧ ys.length = count i ∧ ∀ x, x ∈ ys ↔ F i x)
    (cover : ∀ x, x ∈ xs ↔ ∃ i ∈ idx, F i x)
    (sep : ∀ x, ∀ i ∈ idx, ∀ j ∈ idx, F i x → F j x → i = j) :
    xs.length = (idx.map count).sum := by
  classical
  let members (i : β) := if h : i ∈ idx then Classical.choose (each i h) else []
  have spec (i : β) (hi : i ∈ idx) :
      (members i).Nodup ∧ (members i).length = count i ∧ ∀ x, x ∈ members i ↔ F i x := by
    simpa only [members, hi, dite_true] using Classical.choose_spec (each i hi)
  have ny : (idx.flatMap members).Nodup := by
    refine List.pairwise_flatMap.mpr ⟨fun i hi => (spec i hi).1, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ ni
    rintro i j hi hj ne x hx y hy rfl
    exact ne (sep x i hi j hj (((spec i hi).2.2 x).mp hx) (((spec j hj).2.2 x).mp hy))
  have perm : xs.Perm (idx.flatMap members) := by
    apply (List.perm_ext_iff_of_nodup nx ny).mpr
    intro x
    rw [cover, List.mem_flatMap]
    exact ⟨fun ⟨i, hi, hx⟩ => ⟨i, hi, ((spec i hi).2.2 x).mpr hx⟩,
           fun ⟨i, hi, hx⟩ => ⟨i, hi, ((spec i hi).2.2 x).mp hx⟩⟩
  rw [perm.length_eq, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun i hi => (spec i hi).2.1)

end PrimeGeometry.Layers
