import TenWinner

/-!
# Predicting the shortest formula period from the budget

The staircase prediction uses the lcm of differences of squares
over pairs of nonadjacent indices. The general argument is in
PERIODS.md. Here Lean checks the predicted least divisor periods
for six and ten twos, and the sharp start of the quartic formula.
-/

namespace PrimeGeometry.Layers

/-- An empty lcm is one. At i the non-adjacent indices run from
    zero to i-2 inclusive. -/
def stairPeriod (k : Nat) : Nat :=
  ((List.range (k+1)).flatMap fun i =>
    (List.range (i-1)).map fun j => i^2 - j^2).foldl Nat.lcm 1

theorem staircase_predictions : stairPeriod 3 = 72 ∧ stairPeriod 4 = 720 :=
  by decide +kernel

/-- A precise formula in turns for all widths after the last exception. -/
theorem ten_quartic (n : Nat) (hn : 1441 ≤ n) : Longest n 10 (tenNum n / tenDiv n) := by
  have pos := Nat.pos_of_dvd_of_pos (tenDiv_dvd n (by omega)) (by decide)
  rw [← ten_form n (by omega),Nat.mul_div_cancel_left _ pos]
  exact ten_longest n hn

/-- The predicted difference-of-squares lcm divides every eventually
    valid shift and itself gives a shift at each of the two budgets. -/
theorem predicted_periods :
    (∀ n, 73 ≤ n → sixFactor (n+stairPeriod 3) = sixFactor n) ∧
    (∀ N t, (∀ n, N ≤ n → sixFactor (n+t) = sixFactor n) → stairPeriod 3 ∣ t) ∧
    (∀ n, 1441 ≤ n → tenDiv (n+stairPeriod 4) = tenDiv n) ∧
    (∀ N t, (∀ n, N ≤ n → tenDiv (n+t) = tenDiv n) → stairPeriod 4 ∣ t) := by
  rw [staircase_predictions.1,staircase_predictions.2]
  exact ⟨fun n _ => six_repeat n 1 (by omega),six_least,fun n _ => ten_repeat n (by omega),ten_least⟩

/- All 36 divisors occur in a full block past the last exception. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem ten_curves : ((List.range 720).map (fun r => tenDiv (1441+r))).eraseDups.length = 36 :=
  by decide +kernel

end PrimeGeometry.Layers
