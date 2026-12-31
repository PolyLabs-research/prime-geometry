import Std

/-!
Numerical constraints on short cycles of the disjoint-pair process.

Here n counts pairs, b is the budget, k is the period and d is the total
free supply across the k phases at one column. The arguments below start
from the stated counting and closure equations.
-/

namespace PrimeGeometry

/-- Under the counting equation, the phase closure condition cancels to d ∣ b. -/
theorem closure_iff {n b k d : Nat} (hk : 0 < k) (balance : n + d = k * b) :
    k * d ∣ n + d ↔ d ∣ b := by
  rw [balance, Nat.mul_dvd_mul_iff_left hk]

/-- The period and the free supply are both forced by n and b. -/
theorem forced_candidate {n b k d : Nat} (hb : 0 < b) (hk : 0 < k) (hd : 0 < d)
    (balance : n + d = k * b) (closed : k * d ∣ n + d) :
    k = n / b + 1 ∧ d = b - n % b := by
  have hdb : d ≤ b := Nat.le_of_dvd hb ((closure_iff hk balance).mp closed)
  -- Writing k = q + 1 gives n = q * b + (b - d), with 0 ≤ b - d < b.
  cases k with
  | zero => omega
  | succ q =>
    rw [Nat.succ_mul, Nat.mul_comm q b] at balance
    have hdiv : n / b = q ∧ n % b = b - d :=
      (Nat.div_mod_unique hb).mpr (by omega)
    omega

/-- The candidate always has a positive free supply and satisfies the count.
If its supply divides b, it also satisfies the phase closure condition. -/
theorem candidate_closes {n b : Nat} (hb : 0 < b) (divides : b - n % b ∣ b) :
    0 < b - n % b ∧
    n + (b - n % b) = (n / b + 1) * b ∧
    (n / b + 1) * (b - n % b) ∣ n + (b - n % b) := by
  have hrem := Nat.mod_lt n hb
  have balance : n + (b - n % b) = (n / b + 1) * b := by
    rw [Nat.succ_mul, Nat.mul_comm (n / b) b]
    have := Nat.div_add_mod n b
    omega
  exact ⟨by omega, balance, (closure_iff (Nat.succ_pos _) balance).mpr divides⟩

/-- If every column is occupied and none is a singleton, their total is at
least twice the number of columns. -/
private theorem twice_length_le_sum (counts : List Nat)
    (occupied : ∀ c ∈ counts, 1 ≤ c) (noSingle : 1 ∉ counts) :
    2 * counts.length ≤ counts.sum := by
  induction counts with
  | nil => simp
  | cons a tail ih =>
    have ha : 1 ≤ a := occupied a (by simp)
    have ht := ih (fun c hc => occupied c (by simp [hc]))
      (fun h => noSingle (by simp [h]))
    have hne : a ≠ 1 := fun h => noSingle (by simp [h])
    rw [List.length_cons, List.sum_cons]
    omega

/-- In the short range, a positive free supply forces a singleton column. -/
theorem has_singleton {n b k d : Nat} (counts : List Nat) (width : counts.length = n)
    (hn : 0 < n) (occupied : ∀ c ∈ counts, 1 ≤ c)
    (funded : ∀ c ∈ counts, c ≤ d)
    (balance : counts.sum + d = k * b) (short : k * b < 2 * (n + 1)) :
    1 ∈ counts := by
  apply Decidable.byContradiction
  intro noSingle
  have lower := twice_length_le_sum counts occupied noSingle
  have hd : 2 ≤ d := by
    cases counts with
    | nil => simp at width; omega
    | cons a tail =>
      have ha := occupied a (by simp)
      have had := funded a (by simp)
      have ne : a ≠ 1 := fun h => noSingle (by simp [h])
      omega
  omega

end PrimeGeometry
