import OrbitCount

/-!
# From a list of cycles to all their phases

An exact period bounds the number of states to record for each
representative. The representative condition guarantees that even the
intermediate phases of different cycles are distinct.
-/

namespace PrimeGeometry.OrbitCount

open PrimeGeometry.Stride

variable {α : Type}

private theorem reduce_time (f : α → α) {x : α} {L : Nat} (h : run f L x = x) (i : Nat) :
    run f i x = run f (i % L) x := by
  calc
    _ = run f (L * (i / L) + i % L) x := by rw [Nat.div_add_mod]
    _ = _ := by rw [run_add, repeats f x L h]

/-- Arbitrarily many steps on a cycle preserve its return times. -/
theorem shift_iff (f : α → α) {x : α} {L : Nat} (hl : 0 < L)
    (h : run f L x = x) (i k : Nat) :
    run f k (run f i x) = run f i x ↔ run f k x = x := by
  rw [reduce_time f h i]
  exact return_shift f x h (Nat.le_of_lt (Nat.mod_lt i hl)) k

/-- Any point on a cycle reaches the initial state by going forward. -/
theorem go_back (f : α → α) {x : α} {L : Nat} (hl : 0 < L)
    (h : run f L x = x) (i : Nat) : ∃ j, run f j (run f i x) = x := by
  refine ⟨L - i % L, ?_⟩
  rw [reduce_time f h i, ← run_add, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt i hl)), h]

/-- A list of distinct representatives of disjoint cycles of length L
    enumerates exactly L times as many indexed choices. -/
theorem catalog (f : α → α) (rs : List α) (L : Nat) (hl : 0 < L)
    (nd : rs.Nodup) (per : ∀ r ∈ rs, ∀ k, run f k r = r ↔ L ∣ k)
    (uniq : ∀ r ∈ rs, ∀ s ∈ rs, ∀ t, run f t r = s → r = s) :
    ∃ xs : List α, xs.Nodup ∧ xs.length = rs.length * L ∧
      ∀ x, x ∈ xs ↔ ∃ r ∈ rs, ∃ t, run f t r = x := by
  induction rs with
  | nil => exact ⟨[], by simp⟩
  | cons r rs ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨xs, nx, size, mem⟩ := ih nd (fun s hs => per s (.tail _ hs))
      (fun a ha b hb => uniq a (.tail _ ha) b (.tail _ hb))
    have first := per r (.head _)
    obtain ⟨nr, len, closed, _⟩ := orbit_spec f r L hl first
    refine ⟨orbit f r L ++ xs, ?_, ?_, ?_⟩
    · apply List.nodup_append.mpr
      refine ⟨nr, nx, ?_⟩
      rintro x hx y hy rfl
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨s, hs, t, eq⟩ := (mem _).mp hy
      obtain ⟨j, back⟩ := go_back f hl ((first L).mpr (Nat.dvd_refl L)) i
      have same : s = r := uniq s (.tail _ hs) r (.head _) (t + j) (by rw [run_add, eq, back])
      exact out (same ▸ hs)
    · rw [List.length_append, len, size, List.length_cons, Nat.succ_mul, Nat.add_comm]
    · intro x
      rw [List.mem_append, mem]
      constructor
      · rintro (hx | ⟨s, hs, ht⟩)
        · obtain ⟨i, _, eq⟩ := List.mem_map.mp hx
          exact ⟨r, .head _, i, eq⟩
        · exact ⟨s, .tail _ hs, ht⟩
      · rintro ⟨s, hs, t, rfl⟩
        rcases List.mem_cons.mp hs with rfl | h
        · exact .inl (run_mem closed (List.mem_map.mpr ⟨0, List.mem_range.mpr hl, rfl⟩) t)
        · exact .inr ⟨s, h, t, rfl⟩

end PrimeGeometry.OrbitCount
