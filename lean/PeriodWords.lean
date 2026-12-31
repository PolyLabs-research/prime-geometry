import Unblocked
import TurnCount
import Families

/-!
# Grouping legal words by their first return in turns

The list here specifies the meaning of a period count independently of
the numerical census. We use exact periods, so a word is counted at
its first return only.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Stride PrimeGeometry.OrbitCount
open PrimeGeometry.Examples (Word starts turn after turn_legal starts_nodup)

def Exact (b T : Nat) (w : Word) :=
  0 < T ∧ ∀ k, run (turn b) k w = w ↔ T ∣ k

theorem exact_unique {b T U : Nat} {w : Word} (h : Exact b T w) (l : Exact b U w) :
    T = U := by
  apply Nat.dvd_antisymm
  · exact (h.2 U).mp ((l.2 U).mpr (Nat.dvd_refl U))
  · exact (l.2 T).mp ((h.2 T).mpr (Nat.dvd_refl T))

theorem run_turn (b k : Nat) (w : Word) : run (turn b) k w = after b k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => exact ih (turn b w)

/-- The least period of any word in a visit family, measured in turns. -/
theorem profile_exact {n b H : Nat} {s : Stats} {q : Q}
    (hn : 0 < n) (hp : 0 < s.period) (pr : Profile n b H s q) :
    Exact b (s.period / Nat.gcd n s.period) q.1 := by
  obtain ⟨pos, each, _⟩ := turn_count q (by rwa [pr.width]) s.period hp pr.period
  have here : q ∈ orbit step q s.period := List.mem_map.mpr ⟨0, List.mem_range.mpr hp, rfl⟩
  rw [pr.width] at pos each
  rw [pr.funds] at each
  refine ⟨pos, fun k => ?_⟩
  rw [run_turn]
  exact each q here k

noncomputable def returning (n b T : Nat) : List Word := by
  classical
  exact (starts n b).filter (fun w => decide (Exact b T w))

theorem mem_returning (n b T : Nat) (w : Word) :
    w ∈ returning n b T ↔ w ∈ starts n b ∧ Exact b T w := by
  simp [returning]

theorem returning_nodup (n b T : Nat) : (returning n b T).Nodup :=
  List.Pairwise.filter _ (starts_nodup n b)

/-- There is one representative per turn cycle, with exact division by
    T. The representatives cover every legal word of least period T. -/
theorem returning_reps (n b T : Nat) (ht : 0 < T) :
    ∃ reps : List Word, reps.Nodup ∧ reps.length = (returning n b T).length / T ∧
      (returning n b T).length = reps.length * T ∧
      (∀ r ∈ reps, r ∈ returning n b T) ∧
      (∀ w ∈ returning n b T, ∃ r ∈ reps, ∃ k, run (turn b) k r = w) ∧
      (∀ r ∈ reps, ∀ s ∈ reps, ∀ k, run (turn b) k r = s → r = s) := by
  apply orbit_count (turn b) _ _ (returning_nodup n b T) _ ht
  · intro w hw
    exact ((mem_returning n b T w).mp hw).2.2
  · intro w hw
    obtain ⟨legal, _, per⟩ := (mem_returning n b T w).mp hw
    refine (mem_returning _ _ _ _).mpr ⟨turn_legal _ _ _ legal, ht, fun k => ?_⟩
    have closed := (per T).mpr (Nat.dvd_refl _)
    exact (return_shift (turn b) w closed (i := 1) ht k).trans (per k)

end PrimeGeometry.Layers
