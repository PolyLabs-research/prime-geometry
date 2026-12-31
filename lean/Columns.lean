import Probe

/-!
# Pickup totals of an initially empty probe

For a fixed binary word, increasing capacity never reduces pickups.
The extra pickups from each unit of capacity form a nonincreasing
sequence. These are statements about a scan of the bits alone.
-/

namespace PrimeGeometry.Columns

open PrimeGeometry.Probe

private def advance (k : Nat) (x : Bool) (a : Nat × Nat) : Nat × Nat :=
  ((bit k x a.1).1, a.2 + (bit k x a.1).2)

/-- Adjacent loads differ by at most one. The final two inequalities
    say the excess of the first pickup increment over the second is
    nonnegative and also covers the difference of the two load gaps. -/
private def Inv (k : Nat) (a b c : Nat × Nat) : Prop :=
  a.1 ≤ k ∧ b.1 ≤ k + 1 ∧ c.1 ≤ k + 2 ∧
  a.1 ≤ b.1 ∧ b.1 ≤ a.1 + 1 ∧ b.1 ≤ c.1 ∧ c.1 ≤ b.1 + 1 ∧
  a.2 ≤ b.2 ∧ b.2 ≤ c.2 ∧
  a.2 + c.2 ≤ 2 * b.2 ∧
  a.2 + c.2 + 2 * b.1 ≤ 2 * b.2 + a.1 + c.1

private theorem step (k : Nat) (x : Bool) (a b c : Nat × Nat) (h : Inv k a b c) :
    Inv k (advance k x a) (advance (k+1) x b) (advance (k+2) x c) := by
  unfold Inv at h ⊢
  cases x
  · simp [advance, bit]; omega
  · by_cases ha : a.1 < k <;> by_cases hb : b.1 < k + 1 <;>
      by_cases hc : c.1 < k + 2 <;> simp [advance, bit, ha, hb, hc] <;> omega

private theorem snoc (k : Nat) (ws : List Bool) (x : Bool) :
    scan k (ws ++ [x]) 0 = advance k x (scan k ws 0) := by
  rw [scan_append]
  simp [scan, join, advance]

private theorem invariant (k : Nat) (w : List Bool) :
    Inv k (scan k w 0) (scan (k+1) w 0) (scan (k+2) w 0) := by
  let holds := fun xs => Inv k (scan k xs 0) (scan (k+1) xs 0) (scan (k+2) xs 0)
  have grow : ∀ xs, holds xs → holds (xs ++ w) := by
    induction w with
    | nil => simp
    | cons x ys ih =>
      intro xs h
      rw [List.append_cons]
      apply ih
      unfold holds
      rw [snoc, snoc, snoc]
      exact step k x _ _ _ h
  exact grow [] (by simp [holds, Inv, scan])

theorem monotone (k : Nat) (w : List Bool) :
    (scan k w 0).2 ≤ (scan (k+1) w 0).2 := by
  have h := invariant k w
  unfold Inv at h
  omega

theorem concave (k : Nat) (w : List Bool) :
    (scan k w 0).2 + (scan (k+2) w 0).2 ≤ 2 * (scan (k+1) w 0).2 := by
  have h := invariant k w
  unfold Inv at h
  omega

/-- The number of extra pickups obtained by increasing capacity from
    k+1 to k+2 is at most that obtained by going from k to k+1. -/
theorem increments (k : Nat) (w : List Bool) :
    (scan (k+2) w 0).2 - (scan (k+1) w 0).2 ≤
    (scan (k+1) w 0).2 - (scan k w 0).2 := by
  have h := concave k w
  omega

end PrimeGeometry.Columns
