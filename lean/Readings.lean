import ReadingRaises
import ReadingRepeats
import ReadingPure
import ReadingSharp
import ReadingFamily
import ReadingOnes
import ReadingTies

/-!
# The worst-case number of offset readings

Fix a target with h raises and v repeats. Positions can depend on
the target, but must distinguish it from every rival of the same
budget. The sharp bound is h+v+1 when v is positive and h otherwise.
-/

namespace PrimeGeometry.Squares.Readings

open ReadingSharp

def bound (h v : Nat) := h + v + if v = 0 then 0 else 1

def Minimum (k : Nat) (H V : List Nat) (n : Nat) : Prop :=
  (∃ xs, Identifies k H V xs ∧ xs.length = n) ∧
  ∀ xs, Identifies k H V xs → n ≤ xs.length

variable {k : Nat} {H V : List Nat}

/-- The target lists can be in any order and contain arbitrary repetitions. -/
theorem sufficient (fit : H.sum + V.sum ≤ k)
    (ph : ∀ x ∈ H, 0 < x) (pv : ∀ x ∈ V, 0 < x) :
    ∃ xs, Identifies k H V xs ∧ xs.length ≤ bound H.length V.length := by
  by_cases empty : V = []
  · subst V
    obtain ⟨xs, len, valid, recover⟩ := ReadingPure.samples (k := k) (by simpa using fit) ph
    exact ⟨xs, ⟨valid, fun h v eq => recover h v (by simpa using eq)⟩, by simpa [bound] using len⟩
  obtain ⟨xs, sizeX, okX, left⟩ := ReadingRaises.samples fit ph
  obtain ⟨ys, sizeY, okY, right⟩ := ReadingRepeats.samples fit pv
  refine ⟨xs ++ ys, ⟨?_, ?_⟩, ?_⟩
  · intro i mem
    exact (List.mem_append.mp mem).elim (okX i) (okY i)
  · intro h v cost a b agree
    obtain ⟨raises, total⟩ := left h v cost a (fun i m => agree i (List.mem_append_left _ m))
    exact ⟨raises, right h v raises.sum_nat total b
      (fun i m => agree i (List.mem_append_right _ m))⟩
  · have ne := List.length_pos_iff.mpr empty
    rw [List.length_append, bound, ite_eq_right (by omega)]
    omega

/-- Equality for separated costs. Write the lists in increasing order.
    The cost of a repeat may equal the cost of a raise. -/
theorem exact_separated (fit : H.sum + V.sum ≤ k) (sh : Separated H) (sv : Separated V) :
    Minimum k H V (bound H.length V.length) := by
  have low : ∀ xs, Identifies k H V xs → bound H.length V.length ≤ xs.length := by
    intro xs id
    by_cases empty : V = []
    · subst V
      simpa [bound] using necessary_raises sh (by simpa using fit) id
    · have ne := List.length_pos_iff.mpr empty
      rw [bound, ite_eq_right (by omega)]
      exact necessary_with_repeats empty sh sv fit id
  obtain ⟨xs, id, size⟩ := sufficient fit
    (fun x m => Nat.lt_of_lt_of_le (by decide : 0 < 2) (sh.1 x m))
    (fun x m => Nat.lt_of_lt_of_le (by decide : 0 < 2) (sv.1 x m))
  exact ⟨⟨xs, id, Nat.le_antisymm size (low xs id)⟩, low⟩

open ReadingFamily

/-- At each admissible surplus beyond the separated threshold,
    a target of the prescribed lengths attains the universal bound. -/
theorem worst_case {h v r : Nat} (nonempty : 0 < h+v)
    (room : h*(h+1)+v*(v+1) ≤ r) (fit : r ≤ k) :
    ∃ H V : List Nat, H.length = h ∧ V.length = v ∧ H.sum+V.sum = r ∧
      Separated H ∧ Separated V ∧ Minimum k H V (bound h v) := by
  obtain ⟨H, V, eh, ev, sh, sv, cost⟩ := (exact_cost_iff h v r nonempty).mpr room
  exact ⟨H, V, eh, ev, cost, sh, sv, by
    rw [← eh, ← ev]
    exact exact_separated (by omega) sh sv⟩

/-- Equal costs, with at least two entries on each side. -/
theorem exact_equal {a h v : Nat} (ha : 2 ≤ a) (hh : 2 ≤ h) (hv : 2 ≤ v)
    (fit : h*a+v*a ≤ k) :
    Minimum k (List.replicate h a) (List.replicate v a) 4 := by
  have room : (List.replicate h a).sum + (List.replicate v a).sum ≤ k := by
    simpa [List.sum_replicate_nat] using fit
  exact ⟨⟨_, ReadingTies.sufficient ha hh hv room, rfl⟩,
    fun _ id => ReadingTies.necessary ha hh hv room id⟩

theorem exact_ones {h v : Nat} (hh : 2 ≤ h) (hv : 2 ≤ v) (fit : h+v ≤ k) :
    Minimum k (ReadingOnes.ones h) (ReadingOnes.ones v) 2 :=
  ⟨⟨_, ReadingOnes.sufficient hh fit, rfl⟩,
    fun _ id => ReadingOnes.necessary hh hv fit id⟩

/-- Same height, same surplus and same costs on each side. For n of each
    operation, the gap between the two minima can grow without bound. -/
theorem same_budget {n : Nat} (hn : 2 ≤ n) (fit : n*(n+1)+n*(n+1) ≤ k) :
    (evens n).length = (List.replicate n (n+1)).length ∧
    (evens n).sum = (List.replicate n (n+1)).sum ∧
    Minimum k (evens n) (evens n) (2*n+1) ∧
    Minimum k (List.replicate n (n+1)) (List.replicate n (n+1)) 4 := by
  refine ⟨by simp, by simp [List.sum_replicate_nat], ?_, exact_equal (by omega) hn hn fit⟩
  have sep := separated_evens n
  have exactSize : bound (evens n).length (evens n).length = 2*n+1 := by
    rw [length_evens, bound, ite_eq_right (by omega)]
    omega
  exact exactSize ▸ exact_separated (k := k) (by simpa using fit) sep sep

/-- Two targets at 324 twos with three raises and three repeats each. -/
theorem example_324 :
    Minimum 24 [2,4,6] [2,4,6] 7 ∧ Minimum 24 [4,4,4] [4,4,4] 4 := by
  have verified := same_budget (k := 24) (n := 3) (by decide) (by decide)
  exact verified.2.2

end PrimeGeometry.Squares.Readings
