import Encoding

/-!
# Inverting one layer at a blocked zero

A survivor cannot start a 10. Between two survivors we can therefore read
off exactly the maximal initial run of 10 pairs. Only when the left bit is
1 and the next surviving bit is 0 do we need to reserve one of these pairs.
A final 1 would have required the same reservation against the sentinel.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Elimination

/-- A valid cut is empty or begins at a survivor. A terminal 1 is
    excluded because the appended zero is already part of this pass. -/
private def Cut : List Bool → Prop
  | true :: xs => xs.headD false = true
  | _ => True

private theorem first_bit {xs : List Bool} {ms : List Nat} (hl : xs.length = ms.length) :
    (weave false xs ms).headD false = xs.headD false := by
  cases xs <;> cases ms <;> simp_all [weave]

private theorem weave_cut {xs : List Bool} {ms : List Nat} (hl : xs.length = ms.length) :
    Cut (weave false xs ms) := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    cases ms with
    | nil => trivial
    | cons a ms =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      cases x with
      | false => trivial
      | true =>
        rw [weave, Cut]
        cases h : xs.headD false with
        | false => rfl
        | true =>
          cases a with
          | zero => exact (first_bit hl).trans h
          | succ _ => rfl

private theorem blocks_unique {xs ys : List Bool} (hx : Cut xs) (hy : Cut ys)
    {a b : Nat} (eq : blocks true false a ++ xs = blocks true false b ++ ys) :
    a = b ∧ xs = ys := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨rfl, eq⟩
    | succ b =>
      change xs = true :: false :: _ at eq
      rw [eq] at hx
      contradiction
  | succ a ih =>
    cases b with
    | zero =>
      change true :: false :: _ = ys at eq
      rw [← eq] at hy
      contradiction
    | succ b =>
      simp only [blocks, List.cons_append, List.cons.injEq, true_and] at eq
      obtain ⟨rfl, rfl⟩ := ih eq
      exact ⟨rfl, rfl⟩

/-- The expanded word uniquely specifies both the reduced queue and
    every gap count, even when the two proposed widths differ. -/
theorem weave_inj {xs ys : List Bool} {ms ns : List Nat}
    (hl : xs.length = ms.length) (hr : ys.length = ns.length)
    (he : weave false xs ms = weave false ys ns) : xs = ys ∧ ms = ns := by
  induction xs generalizing ys ms ns with
  | nil =>
    cases ms <;> cases ys <;> cases ns <;> simp_all [weave]
  | cons x xs ih =>
    cases ms with
    | nil => simp at hl
    | cons a ms =>
      cases ys with
      | nil => simp [weave] at he
      | cons y ys =>
        cases ns with
        | nil => simp at hr
        | cons b ns =>
          simp only [List.length_cons, Nat.succ.injEq] at hl hr
          simp only [weave, List.cons.injEq] at he
          obtain ⟨rfl, he⟩ := he
          obtain ⟨counts, tails⟩ := blocks_unique (weave_cut hl) (weave_cut hr) he
          obtain ⟨rfl, rfl⟩ := ih hl hr tails
          rw [Nat.add_right_cancel counts]
          exact ⟨rfl, rfl⟩

private theorem tail_end (x : Bool) (xs : List Bool)
    (he : (x :: xs).getLast? ≠ some true) : xs.getLast? ≠ some true := by
  cases xs with
  | nil => simp
  | cons _ _ => exact he

private theorem split_blocks (w : List Bool) (he : w.getLast? ≠ some true) :
    ∃ a ys, w = blocks true false a ++ ys ∧ Cut ys ∧ ys.getLast? ≠ some true := by
  induction w using erasePairs.induct with
  | case1 => exact ⟨0, [], rfl, trivial, he⟩
  | case2 => simp at he
  | case3 xs _ => exact ⟨0, false :: xs, rfl, trivial, he⟩
  | case4 xs ih =>
    obtain ⟨a, ys, h, hc, hf⟩ := ih (tail_end _ _ (tail_end _ _ he))
    exact ⟨a+1, ys, by rw [h]; rfl, hc, hf⟩
  | case5 xs _ => exact ⟨0, true :: true :: xs, rfl, rfl, he⟩

private theorem decode (w : List Bool) (hc : Cut w) (he : w.getLast? ≠ some true) :
    ∃ xs ms, xs.length = ms.length ∧ weave false xs ms = w := by
  match w with
  | [] => exact ⟨[], [], rfl, rfl⟩
  | x :: ws =>
    obtain ⟨a, ys, hw, hy, hf⟩ := split_blocks ws (tail_end x ws he)
    have dec : ys.length < (x :: ws).length := by rw [hw]; simp; omega
    obtain ⟨xs, ms, hl, hwv⟩ := decode ys hy hf
    have hk : peak x (xs.headD false) ≤ a := by
      rw [← first_bit hl, hwv]
      cases a with
      | succ a => unfold peak; split <;> omega
      | zero =>
        rw [hw] at hc
        cases x with
        | false => exact Nat.le_refl 0
        | true =>
          change ys.headD false = true at hc
          rw [hc]; exact Nat.le_refl 0
    refine ⟨x :: xs, (a - peak x (xs.headD false)) :: ms, by simp [hl], ?_⟩
    rw [weave, Nat.sub_add_cancel hk, hwv, hw]
termination_by w.length

/-- Every word beginning and ending with 0 can be reconstructed. -/
theorem weave_surj (w : List Bool) (hf : w.head? = some false) (hl : w.getLast? = some false) :
    ∃ xs ms, xs.head? = some false ∧ xs.length = ms.length ∧ weave false xs ms = w := by
  have hc : Cut w := by
    cases w with
    | nil => trivial
    | cons x xs =>
      simp at hf
      subst x
      trivial
  obtain ⟨xs, ms, h, eq⟩ := decode w hc (by simp [hl])
  refine ⟨xs, ms, ?_, h, eq⟩
  rw [← eq] at hf
  cases xs <;> cases ms <;> simp_all [weave]

private theorem erase_blocks (a : Nat) (xs : List Bool) :
    erasePairs (blocks true false a ++ xs) = ((erasePairs xs).1, (erasePairs xs).2 + a) := by
  induction a with
  | zero => simp [blocks]
  | succ a ih => simp [blocks, erasePairs, ih, Nat.add_assoc]

private theorem erase_cut (x : Bool) (xs : List Bool) (hc : Cut (x :: xs)) :
    erasePairs (x :: xs) = (x :: (erasePairs xs).1, (erasePairs xs).2) := by
  cases x with
  | false => rfl
  | true =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change y = true at hc
      subst y
      rfl

/-- Simultaneous deletion recovers the shorter word and counts precisely
    the mandatory descents and all extra insertions. -/
theorem erase_weave (xs : List Bool) (ms : List Nat) (hl : xs.length = ms.length) :
    erasePairs (weave false xs ms) = (xs, ms.sum + peaks false xs) := by
  induction xs generalizing ms with
  | nil => cases ms <;> first | rfl | simp at hl
  | cons x xs ih =>
    cases ms with
    | nil => simp at hl
    | cons a ms =>
      have hc := weave_cut hl
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [weave] at hc ⊢
      rw [erase_cut _ _ hc, erase_blocks, ih ms hl, peaks, List.sum_cons]
      simp only [Prod.mk.injEq, true_and]
      omega

end PrimeGeometry.Layers
