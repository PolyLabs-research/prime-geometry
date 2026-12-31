import Expansion
import Decode

/-!
# Coverage of the blocked states

The first zero survives at a block. Appending the emitted zero gives a
word for which deletion has a unique inverse, with at least one pair
removed whenever the budget is positive. This lets the same construction
be repeated on the shorter blocked queue.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Elimination

/-- Setting the right neighbour to 1 counts exactly the descents inside
    a word. Each contributes one deleted pair. -/
theorem peaks_erase (xs : List Bool) : peaks true xs = (erasePairs xs).2 := by
  induction xs using erasePairs.induct <;>
    simp [peaks, peak, erasePairs, *, Nat.add_comm]
  rename_i xs ih
  simpa [peaks, peak] using ih

private theorem blocked_peaks {q : Q} (hb : Block q) :
    height q = peaks false q.1 := by
  rw [height, emit, hb.1, hb.2]; rfl

/-- At a block the height is the actual number deleted, including the
    final gap against the appended zero. -/
theorem blocked_height {q : Q} (hb : Block q) :
    height q = (erasePairs (q.1 ++ [false])).2 := by
  rw [blocked_peaks hb, ← peaks_erase, peaks_end]; rfl

private theorem peaks_pos (xs : List Bool) (h : true ∈ xs) : 0 < peaks false xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [peaks]
    by_cases ht : true ∈ xs
    · exact Nat.add_pos_right _ (ih ht)
    · have head : xs.headD false = false := by
        cases xs with
        | nil => rfl
        | cons y ys => cases y <;> simp_all
      have hx := (List.mem_cons.mp h).resolve_right ht
      rw [head, ← hx]
      exact Nat.add_pos_left (Nat.lt_succ_self 0) _

/-- The height gained by expanding is exactly the sum of extra counts. -/
theorem expanded_height {p : Phase} (hp : Fits p) (bp : Block p.1) :
    height (expand p) = p.2.sum + height p.1 := by
  rw [blocked_height ((expanded_block p hp).mpr bp), blocked_cut p hp.pos hp.len bp,
    erase_weave _ _ hp.len, blocked_peaks bp]

/-- Expanding at a blocked cut determines both inputs uniquely. -/
theorem expand_inj {p r : Phase} (hp : Fits p) (hr : Fits r)
    (bp : Block p.1) (br : Block r.1) (e : expand p = expand r) : p = r := by
  have eq : weave false p.1.1 p.2 = weave false r.1.1 r.2 := by
    rw [← blocked_cut p hp.pos hp.len bp, ← blocked_cut r hr.pos hr.len br, e]
  obtain ⟨words, gaps⟩ := weave_inj hp.len hr.len eq
  exact Prod.ext (Prod.ext words (bp.2.trans br.2.symm)) gaps

/-- Every blocked start at positive budget comes from a shorter blocked
    queue and a valid list of gap counts. -/
theorem reduce_blocked (q : Q) (hq : 0 < q.1.length) (hb : Block q)
    (pos : 0 < budget q) : ∃ p : Phase, Fits p ∧ Block p.1 ∧ expand p = q := by
  have first : (q.1 ++ [false]).head? = some false := by
    have hf := hb.1
    unfold front at hf
    cases h : q.1 <;> simp_all
  obtain ⟨xs, ms, beginZero, len, eq⟩ :=
    weave_surj _ first (by simp)
  obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp beginZero
  let p : Phase := ((false :: ys, 0), ms)
  have ne : 0 < p.1.1.length := Nat.zero_lt_succ _
  have bp : Block p.1 := ⟨rfl, rfl⟩
  have cut := (blocked_cut p ne len bp).trans eq
  have orig : expand p = q := Prod.ext (List.append_cancel_right cut) hb.2.symm
  refine ⟨p, ⟨ne, len, ?_⟩, bp, orig⟩
  have positive : 0 < height q := by
    rw [blocked_peaks hb]
    rw [budget, hb.2, Nat.add_zero] at pos
    exact peaks_pos _ (List.count_pos_iff.mp pos)
  rw [blocked_height hb, ← eq, erase_weave _ _ len] at positive
  rw [blocked_peaks bp]
  exact positive

/-- At zero budget there is a single state for each width. -/
theorem zero_base (q : Q) (_hq : 0 < q.1.length) (b : budget q = 0) :
    q = (List.replicate q.1.length false, 0) := by
  unfold budget at b
  have ht := List.count_eq_zero.mp (show q.1.count true = 0 by omega)
  refine Prod.ext (List.eq_replicate_iff.mpr ⟨rfl, ?_⟩) (show q.2 = 0 by omega)
  intro x hx
  cases x
  · rfl
  · contradiction

end PrimeGeometry.Layers
