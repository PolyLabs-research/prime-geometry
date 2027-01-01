module

public import OverlapCore

/-!
# Signed sums over neighbouring quotient bands

Each row with quotient q belongs to the interval (n/(q+1), n/q].
The weight is constant on that interval, so its signed contribution
is the weight times the difference of the two endpoint values.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- The common weight of rows of quotient q at square height m². -/
noncomputable def bandWeight (m q : ℕ) : ℝ :=
  rowWeight (depthWeight (overlapCut m)) q

/-- The signed change across one band, including its upper endpoint. -/
noncomputable def bandDiff (f : ℕ → ℝ) (n q : ℕ) : ℝ :=
  f (n/q) - f (n/(q+1))

/-- Keep every contribution signed when combining bands from a through b−1. -/
noncomputable def bandTotal (m a b : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Ico a b, bandWeight m q * bandDiff f (m^2) q

private theorem single_band (w f : ℕ → ℝ) (n q : ℕ) (hq : 0 < q) :
    ∑ j ∈ Ioc (n/(q+1)) (n/q), w (n/j) * (f j - f (j-1)) =
      w q * bandDiff f n q := by
  have hle : n/(q+1) ≤ n/q := Nat.div_le_div_left (Nat.le_succ _) hq
  calc
    _ = w q * ∑ j ∈ Ioc (n/(q+1)) (n/q), (f j - f (j-1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
      have he : n/j = q := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hq).mp hu
        · rw [Nat.mul_comm]
          exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mp hl
      rw [he]
    _ = _ := by
      unfold bandDiff
      congr 1
      generalize n/q = k at hle ⊢
      induction k, hle using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [sum_Ioc_succ_top hk, ih, Nat.add_sub_cancel]
        ring

/-- A row interval with arbitrary quotient weights breaks into complete
bands, including any bands with no integer rows. -/
theorem rows_to_bands (w f : ℕ → ℝ) (n a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∑ j ∈ Ioc (n/b) (n/a), w (n/j) * (f j - f (j-1)) =
      ∑ q ∈ Ico a b, w q * bandDiff f n q := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have h₁ : n/(b+1) ≤ n/b := Nat.div_le_div_left (Nat.le_succ _) (ha.trans_le hb)
    have h₂ : n/b ≤ n/a := Nat.div_le_div_left hb ha
    rw [← sum_Ioc_consecutive _ h₁ h₂, single_band w f n b (ha.trans_le hb),
      ih, sum_Ico_succ_top hb, add_comm]

/-- The signed test equals the sum over bands with 15L ≤ q < m. -/
theorem overlapCore_bands (m : ℕ) :
    overlapCore m = bandTotal m (15*overlapLevel m) m thetaError := by
  have hL : 0 < overlapLevel m := Nat.succ_pos _
  have ha : 0 < 15*overlapLevel m := by positivity
  by_cases h : 15*overlapLevel m ≤ m
  · have hm : 0 < m := ha.trans_le h
    have he := rows_to_bands (bandWeight m) thetaError (m^2) _ m ha h
    rw [show m^2 / m = m by rw [sq, Nat.mul_div_cancel _ hm]] at he
    exact he
  · have he : m^2 / (15*overlapLevel m) ≤ m :=
      Nat.div_le_of_le_mul (by rw [sq]; exact Nat.mul_le_mul_right m (by omega))
    rw [overlapCore, bandTotal, Ioc_eq_empty (not_lt.mpr he),
      Ico_eq_empty (by omega : ¬ 15*overlapLevel m < m), sum_empty, sum_empty]

end PrimeGeometry.Layers
