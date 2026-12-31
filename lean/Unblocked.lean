import QueueWalk
import OrbitCount
import Patterns

/-!
# The cycles without a blocked visit

Two complete turns suffice to decide whether any visit will be blocked.
If all those visits flip, we have complemented the queue twice. We prove
that the remaining starts split into two-cycles of the original turn map.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Stride PrimeGeometry.Examples PrimeGeometry.OrbitCount

def Unblocked (q : Q) : Prop := ∀ k, ¬ Block (run step k q)

theorem Unblocked.shift {q : Q} (h : Unblocked q) (k : Nat) : Unblocked (run step k q) := by
  intro i
  rw [← run_add]
  exact h _

private theorem flip_prefix (xs ys : Word) (f : Nat)
    (h : ∀ i, i < xs.length → ¬ Block (run step i (xs ++ ys, f))) :
    (run step xs.length (xs ++ ys, f)).1 = ys ++ xs.map Bool.not := by
  induction xs generalizing ys f with
  | nil => simp [run]
  | cons x xs ih =>
    have first := h 0 (Nat.zero_lt_succ _)
    have flips : (Probe.visit f x).1 = !x := by
      cases x <;> cases f <;> first | rfl | exact False.elim (first ⟨rfl, rfl⟩)
    rw [List.length_cons, run, List.cons_append, step_cons, List.append_assoc, ih]
    · simp [flips]
    · intro i hi
      have next := h (i+1) (Nat.succ_lt_succ hi)
      rwa [run, List.cons_append, step_cons, List.append_assoc] at next

theorem flip_turn (q : Q) (h : ∀ k, k < q.1.length → ¬ Block (run step k q)) :
    (run step q.1.length q).1 = q.1.map Bool.not := by
  simpa using flip_prefix q.1 [] q.2 (by simpa using h)

/-- No future block is possible if none occurred in the first two turns. -/
theorem unblocked_iff (q : Q) (hq : 0 < q.1.length) :
    Unblocked q ↔ ∀ k, k < 2 * q.1.length → ¬ Block (run step k q) := by
  refine ⟨fun h k _ => h k, fun h => ?_⟩
  have first := flip_turn q (fun k hk => h k (by omega))
  have len := (run_props q hq q.1.length).1
  have second := flip_turn (run step q.1.length q) (by
    intro k hk
    rw [← run_add]
    exact h _ (by omega))
  have words : (run step (2 * q.1.length) q).1 = q.1 := by
    rw [len] at second
    rw [Nat.two_mul, run_add, second, first]
    simp [List.map_map, Function.comp_def]
  have closed : run step (2 * q.1.length) q = q := by
    refine Prod.ext words ?_
    have b := (run_props q hq (2 * q.1.length)).2.1
    unfold budget at b
    rw [words] at b
    omega
  intro k
  let n := 2 * q.1.length
  conv => rhs; arg 1; arg 2; rw [← Nat.div_add_mod k n]
  rw [run_add, repeats step q n closed]
  exact h _ (Nat.mod_lt k (by omega))

private theorem count_complement (w : Word) :
    w.count true + (w.map Bool.not).count true = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp <;> omega

/-- The word and its complement must both fit. At equality each would
    start with no free two, and one of their front bits must be zero. -/
theorem Unblocked.budget_bound {q : Q} (h : Unblocked q) (hq : 0 < q.1.length) :
    q.1.length < 2 * budget q := by
  have first := flip_turn q (fun k _ => h k)
  have b := (run_props q hq q.1.length).2.1
  have counts := count_complement q.1
  have now : ¬ Block q := h 0
  have later := h q.1.length
  unfold Block front at now later
  unfold budget at b ⊢
  rw [first] at later b
  have different : (q.1.map Bool.not).headD false = !(q.1.headD false) := by
    cases hw : q.1 with
    | nil => simp [hw] at hq
    | cons _ _ => rfl
  rw [different] at later
  cases hx : q.1.headD false <;> rw [hx] at now later <;> simp at now later <;> omega

/-- The first positive return in whole turns is exactly two. -/
theorem Unblocked.period {q : Q} (h : Unblocked q) (hq : 0 < q.1.length) (k : Nat) :
    run (turn (budget q)) k q.1 = q.1 ↔ 2 ∣ k := by
  have first := flip_turn q (fun k _ => h k)
  have second := flip_turn (run step q.1.length q) (fun k _ => h.shift _ k)
  have one : turn (budget q) q.1 = (run step q.1.length q).1 := by
    simpa [after] using after_eq q hq 1
  have two : run (turn (budget q)) 2 q.1 = q.1 := by
    change after (budget q) 2 q.1 = q.1
    rw [after_eq q hq, Nat.mul_two, run_add]
    rw [(run_props q hq q.1.length).1] at second
    rw [second, first]
    simp [List.map_map, Function.comp_def]
  apply return_iff _ _ 2 (by decide) two _ k
  intro i hi lt
  have eq : i = 1 := by omega
  rw [eq]
  change turn (budget q) q.1 ≠ q.1
  rw [one, first]
  cases hw : q.1 with
  | nil => simp [hw] at hq
  | cons x xs => cases x <;> simp

def initQueue (b : Nat) (w : Word) : Q := (w, b - w.count true)

theorem init_budget (b : Nat) (w : Word) (hw : w.count true ≤ b) :
    budget (initQueue b w) = b :=
  Nat.add_sub_of_le hw

theorem init_turn (b : Nat) (w : Word) (hp : 0 < w.length) (hw : w.count true ≤ b) :
    initQueue b (turn b w) = run step w.length (initQueue b w) := by
  have bits : turn b w = (run step w.length (initQueue b w)).1 := by
    simpa [turn, initQueue] using (sweep_step w [] (b - w.count true)).symm
  refine Prod.ext bits ?_
  have hb := (run_props (initQueue b w) hp w.length).2.1
  rw [init_budget b w hw] at hb
  unfold budget at hb
  change b - (turn b w).count true = _
  rw [bits]
  omega

def hasBlock (b : Nat) (w : Word) : Bool :=
  (List.range (2 * w.length)).any fun k =>
    let q := run step k (initQueue b w)
    !front q && q.2 == 0

theorem no_block_iff (b : Nat) (w : Word) (hp : 0 < w.length) :
    hasBlock b w = false ↔ Unblocked (initQueue b w) := by
  rw [unblocked_iff _ hp]
  simp [hasBlock, List.any_eq_false, Block, initQueue]

def blockedStarts (n b : Nat) := (starts n b).filter (hasBlock b)

def unblockedStarts (n b : Nat) := (starts n b).filter (fun w => !hasBlock b w)

theorem mem_unblockedStarts (n b : Nat) (w : Word) (hn : 0 < n) :
    w ∈ unblockedStarts n b ↔ w ∈ starts n b ∧ Unblocked (initQueue b w) := by
  simp only [unblockedStarts, List.mem_filter, Bool.not_eq_true']
  apply and_congr_right
  intro hw
  exact no_block_iff b w (by rwa [((mem_starts n b w).mp hw).1])

theorem mem_blockedStarts (n b : Nat) (w : Word) (hn : 0 < n) :
    w ∈ blockedStarts n b ↔ w ∈ starts n b ∧ ∃ k, Block (run step k (initQueue b w)) := by
  rw [blockedStarts, List.mem_filter]
  apply and_congr_right
  intro hw
  have hp : 0 < w.length := by rwa [((mem_starts n b w).mp hw).1]
  rw [← Bool.not_eq_false, no_block_iff b w hp, Unblocked]
  exact ⟨fun h => by
    obtain ⟨k, hk⟩ := Classical.not_forall.mp h
    exact ⟨k, Classical.byContradiction hk⟩, fun ⟨k, hk⟩ h => h k hk⟩

theorem no_unblocked (n b : Nat) (hn : 0 < n) (small : 2*b ≤ n) :
    unblockedStarts n b = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  obtain ⟨hw, hu⟩ := (mem_unblockedStarts n b w hn).mp hw
  obtain ⟨len, h⟩ := (mem_starts n b w).mp hw
  have bound := hu.budget_bound (show 0 < w.length by omega)
  rw [init_budget b w h, show (initQueue b w).1 = w by rfl] at bound
  omega

/-- Removing the starts whose orbits contain a block leaves disjoint
    pairs. The equality with twice the number of representatives proves
    that the division is exact. The last two clauses give coverage and
    uniqueness under the original turn rule. -/
theorem unblocked_turn_count (n b : Nat) (hn : 0 < n) :
    ∃ reps : List Word, reps.Nodup ∧
      reps.length = ((starts n b).length - (blockedStarts n b).length) / 2 ∧
      (starts n b).length = (blockedStarts n b).length + reps.length * 2 ∧
      (∀ r ∈ reps, r ∈ unblockedStarts n b) ∧
      (∀ w ∈ unblockedStarts n b, ∃ r ∈ reps, ∃ k, run (turn b) k r = w) ∧
      (∀ r ∈ reps, ∀ s ∈ reps, ∀ k, run (turn b) k r = s → r = s) := by
  have nd : (unblockedStarts n b).Nodup := List.Pairwise.filter _ (starts_nodup n b)
  have closed : ∀ w ∈ unblockedStarts n b, turn b w ∈ unblockedStarts n b := by
    intro w hw
    obtain ⟨hw, hu⟩ := (mem_unblockedStarts n b w hn).mp hw
    obtain ⟨len, bound⟩ := (mem_starts n b w).mp hw
    apply (mem_unblockedStarts _ _ _ hn).mpr
    refine ⟨turn_legal _ _ _ hw, ?_⟩
    rw [init_turn b w (by omega) bound]
    exact hu.shift _
  have period : ∀ w ∈ unblockedStarts n b, ∀ k, run (turn b) k w = w ↔ 2 ∣ k := by
    intro w hw k
    obtain ⟨hw, hu⟩ := (mem_unblockedStarts n b w hn).mp hw
    obtain ⟨len, bound⟩ := (mem_starts n b w).mp hw
    have h := hu.period (show 0 < w.length by omega) k
    rwa [init_budget b w bound] at h
  have size : (blockedStarts n b).length + (unblockedStarts n b).length = (starts n b).length :=
    by simpa [blockedStarts, unblockedStarts] using
      (List.filter_append_perm (hasBlock b) (starts n b)).length_eq
  obtain ⟨reps, nr, count, div, mem, cover, unique⟩ :=
    orbit_count (turn b) (unblockedStarts n b) 2 nd closed (by decide) period
  exact ⟨reps, nr, by omega, by omega, mem, cover, unique⟩

open PrimeGeometry.Patterns

private theorem starts_zero (n : Nat) : (starts (n+1) 0).length = (starts n 0).length := by
  simp [starts, words, List.filter_map, Function.comp_def]

private theorem starts_succ (n b : Nat) :
    (starts (n+1) (b+1)).length = (starts n (b+1)).length + (starts n b).length := by
  simp [starts, words, List.filter_map, Function.comp_def]

private theorem binom_sum_succ (n b : Nat) :
    ((List.range (b+2)).map (binom (n+1))).sum =
    ((List.range (b+2)).map (binom n)).sum + ((List.range (b+1)).map (binom n)).sum := by
  induction b with
  | zero => simp [List.range_succ, binom]; omega
  | succ b ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    rw [List.map_append, List.sum_append]
    conv => rhs; rhs; rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton, binom]
    ac_rfl

/-- The total before subtracting blocked starts is the partial binomial sum. -/
theorem starts_length (n b : Nat) :
    (starts n b).length = ((List.range (b+1)).map (binom n)).sum := by
  induction n generalizing b with
  | zero =>
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ← ih]
      simp [starts, words, binom]
  | succ n ih =>
    cases b with
    | zero => rw [starts_zero, ih]; simp [List.range_succ, binom]
    | succ b => rw [starts_succ, ih, ih, binom_sum_succ]

end PrimeGeometry.Layers
