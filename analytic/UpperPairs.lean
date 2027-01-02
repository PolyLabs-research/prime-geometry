module

public import UpperTerms

/-!
# Pairing consecutive jumps at a fixed width

Start the blocks at the low end of the quotient interval. Moving
forward by one width takes each even block to its odd partner and
reverses the sign at every hit. Only a final incomplete pair can
leave an unmatched hit.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem width_flip (u n : ℕ) (hu : 1 ≤ u) (hn : 1 ≤ n) :
    dilatedSign u (n+u) = -dilatedSign u n := by
  unfold dilatedSign
  simp only [Nat.dvd_add_self_right, Nat.add_div_right _ hu]
  by_cases hd : u ∣ n
  · have hq := Nat.div_pos (Nat.le_of_dvd hn hd) hu
    rw [ite_eq_left hd, ite_eq_left hd, show n/u + 1 - 1 = n/u - 1 + 1 by omega, pow_succ]
    ring
  simp [hd]

/-- At positive quotients, one width reverses the jump for every offset. -/
theorem dilatedSign_shift (u t x : ℕ) (ht : 1 ≤ t) (hu : 1 ≤ u) :
    dilatedSign u (t+u+x) = -dilatedSign u (t+x) := by
  rw [Nat.add_right_comm t u x, width_flip _ _ hu (by omega)]

private theorem odd_blocks (z : ℕ → ℝ) (A b u x : ℕ) (hA : 1 ≤ A) (hu : 1 ≤ u) :
    (∑ t ∈ Ico A b with (t-A)/u % 2 = 0 ∧ t+u < b, -(dilatedSign u (t+x) * z (t+u))) =
      ∑ t ∈ Ico A b with ¬ (t-A)/u % 2 = 0, dilatedSign u (t+x) * z t := by
  have step (t : ℕ) (ht : A ≤ t) : (t+u-A)/u = (t-A)/u+1 := by
    rw [show t+u-A = t-A+u by omega, Nat.add_div_right _ hu]
  refine sum_bij (fun t _ => t+u) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_Ico] at ht ⊢
    rw [step t ht.1.1]
    omega
  · intro t _ s _ he
    exact Nat.add_right_cancel he
  · intro s hs
    simp only [mem_filter, mem_Ico] at hs
    have hl : u ≤ s-A := by
      by_contra! h
      exact hs.2 (by rw [Nat.div_eq_of_lt h])
    refine ⟨s-u, ?_, by omega⟩
    have h := step (s-u) (by omega)
    rw [Nat.sub_add_cancel (by omega : u ≤ s)] at h
    simp only [mem_filter, mem_Ico]
    omega
  · intro t ht
    have ha := (mem_Ico.mp (mem_filter.mp ht).1).1
    rw [dilatedSign_shift u t x (hA.trans ha) hu, neg_mul]

/-- Pairing from the first hit leaves only the high end exposed. -/
theorem upperAtom_pair (z : ℕ → ℝ) (A b u x : ℕ) (hA : 1 ≤ A) (hu : 1 ≤ u) :
    upperAtom z A b u x = pairedAtom z A b u x + edgeAtom z A b u x := by
  unfold upperAtom pairedAtom edgeAtom
  rw [← sum_filter_add_sum_filter_not _ (fun t : ℕ => (t-A)/u % 2 = 0),
    ← sum_filter_add_sum_filter_not _ (fun t : ℕ => t+u < b),
    ← odd_blocks z A b u x hA hu]
  simp only [filter_filter, not_lt, mul_sub, sum_sub_distrib, sum_neg_distrib]
  ring

end PrimeGeometry.Layers
