import Families
import Reduction
import TurnCount
import Catalog
import Unblocked

/-!
# Every blocked cycle has a label

Choose any blocked visit on the cycle. The inverse at this cut recovers
a shorter blocked queue and a gap pattern. The budget drops by the
deletion height, so repetition must end at the all-zero base.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Stride PrimeGeometry.OrbitCount PrimeGeometry.Patterns
open PrimeGeometry.Examples

private theorem empty_height (n : Nat) : height (List.replicate n false, 0) = 0 := by
  have h : peaks false (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, peaks, ih]; rfl
  unfold height
  have z : emit (List.replicate n false, 0) = false := by
    cases n <;> rfl
  rw [z]
  exact h

/-- The label obtained from any blocked cycle has the prescribed
    budget and the actual first deletion height. -/
theorem family_exists (q : Q) (hq : 0 < q.1.length)
    (hb : ∃ t, Block (run step t q)) :
    ∃ a : Label, Valid q.1.length a ∧ (columns a).sum = budget q ∧
      top a = height q ∧ Family q.1.length a q := by
  by_cases b : budget q = 0
  · have eq := zero_base q hq b
    refine ⟨[], hq, b.symm, ?_, eq⟩
    exact (congrArg height eq |>.trans (empty_height _)).symm
  obtain ⟨t, block⟩ := hb
  obtain ⟨len, bud, high⟩ := run_props q hq t
  obtain ⟨p, hp, bp, back⟩ := reduce_blocked (run step t q) (by rwa [len])
    block (by rw [bud]; omega)
  obtain ⟨width, spent⟩ := expanded_size p hp.pos hp.len
  have H := expanded_height hp bp
  rw [back, len] at width
  rw [back, bud] at spent
  rw [back, high] at H
  have pos := hp.layer
  have ne := hp.pos
  have shorter : budget p.1 < budget q := by omega
  obtain ⟨a, valid, sum, first, family⟩ := family_exists p.1 hp.pos ⟨0, bp⟩
  obtain ⟨d, hd, dvd, per⟩ := exists_period p.2 (by rwa [← hp.len])
  have reduced : q.1.length + 1 - 2 * height q = p.1.1.length := by omega
  have extras : height q - top a = p.2.sum := by omega
  refine ⟨(height q,d) :: a, ?_, ?_, rfl, ?_⟩
  · rw [Valid, reduced]
    exact ⟨by omega, by omega, by omega, hp.len.symm ▸ dvd, valid⟩
  · change height q + (columns a).sum = budget q
    omega
  · rw [Family, reduced, extras]
    obtain ⟨L, hl, closed⟩ := step_period q hq
    obtain ⟨j, hj⟩ := go_back step hl ((closed L).mpr (Nat.dvd_refl L)) t
    refine ⟨p, family, ?_, j, by rwa [back]⟩
    exact (mem_exactPatterns _ _ _ _ hd).mpr ⟨hp.len.symm, rfl, per⟩
termination_by budget q

/-- Coverage in terms of the original enumeration of legal starts. -/
theorem blocked_label (n b : Nat) (hn : 0 < n) (w : List Bool)
    (hw : w ∈ blockedStarts n b) :
    ∃ a : Label, Valid n a ∧ (columns a).sum = b ∧ Family n a (initQueue b w) := by
  obtain ⟨legal, hb⟩ := (mem_blockedStarts n b w hn).mp hw
  obtain ⟨len, ok⟩ := (mem_starts n b w).mp legal
  have width : (initQueue b w).1.length = n := len
  obtain ⟨a, valid, sum, _, family⟩ := family_exists (initQueue b w) (by rwa [width]) hb
  rw [width] at valid family
  exact ⟨a, valid, sum.trans (init_budget b w ok), family⟩

end PrimeGeometry.Layers
