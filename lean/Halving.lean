import Switch
import Probe

/-!
# One high choice moves from position two to position three

At thirteen pairs and six twos both starts have the same probe totals.
A single pass over each orbit checks the first return under the original
turn function, including every positive time below the claimed period.
-/

namespace PrimeGeometry.Halving

open PrimeGeometry.Examples

/-- The arguments are the one-based positions of the high choices. -/
def seed (high : List Nat) : Word :=
  (List.range 13).map fun i => high.contains (i+1)

def second : Word := seed [2, 5, 6, 9, 10, 12]  -- 0100110011010
def third  : Word := seed [3, 5, 6, 9, 10, 12]  -- 0010110011010

/-- No twos are free at either start. The first two probe totals
    give column heights four and two, using the whole budget. -/
theorem same_totals :
    ∀ w ∈ [second, third], w.length = 13 ∧ w.count true = 6 ∧
      Probe.energy 1 0 w = 4 ∧ Probe.energy 2 0 w = 6 := by
  decide

/-- Hit the target on the last step and avoid it at every preceding step. -/
private def hit (target : Word) : Nat → Word → Bool
  | 0, w => w == target
  | k+1, w => (w != target) && hit target k (turn 6 w)

private theorem hit_spec (target : Word) (n : Nat) (w : Word)
    (ok : hit target n w = true) :
    after 6 n w = target ∧ ∀ t, t < n → after 6 t w ≠ target := by
  induction n generalizing w with
  | zero => simpa [hit, after] using ok
  | succ n ih =>
    simp [hit] at ok
    obtain ⟨ends, skips⟩ := ih (turn 6 w) ok.2
    refine ⟨ends, ?_⟩
    intro t lt
    cases t with
    | zero => exact ok.1
    | succ t => exact skips t (Nat.lt_of_succ_lt_succ lt)

private theorem first (w : Word) (n : Nat) (ok : hit w n (turn 6 w) = true) :
    after 6 (n+1) w = w ∧ ∀ t, 0 < t → t < n+1 → after 6 t w ≠ w := by
  obtain ⟨ends, skips⟩ := hit_spec w n (turn 6 w) ok
  refine ⟨ends, ?_⟩
  intro t pos lt
  cases t with
  | zero => omega
  | succ t => exact skips t (Nat.lt_of_succ_lt_succ lt)

set_option maxRecDepth 4096

theorem second_period :
    after 6 94 second = second ∧
    ∀ t, 0 < t → t < 94 → after 6 t second ≠ second :=
  first second 93 (by decide)

theorem third_period :
    after 6 47 third = third ∧
    ∀ t, 0 < t → t < 47 → after 6 t third ≠ third :=
  first third 46 (by decide)

/-- Both lists use the same thirteen pairs with a budget of six twos.
    This checks the summands and the sum, given the pair list. -/
theorem same_sum_1301 :
    let lows := [11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197]
    let a := [11, 19, 29, 41, 61, 73, 101, 107, 139, 151, 179, 193, 197]
    let b := [11, 17, 31, 41, 61, 73, 101, 107, 139, 151, 179, 193, 197]
    Switch.selected lows second = a ∧ Switch.selected lows third = b ∧
    lows.sum + 2 * 6 = 1301 ∧ a.sum = 1301 ∧ b.sum = 1301 ∧
    Switch.Least 6 94 second ∧ Switch.Least 6 47 third := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact ⟨by decide, second_period⟩
  · exact ⟨by decide, third_period⟩

end PrimeGeometry.Halving
