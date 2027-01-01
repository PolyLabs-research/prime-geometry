module

public import MixMean
public import MixCost
public import MixRows

/-!
# One finite average that cancels every row simultaneously

A step u reverses the sign of the centred u-block. We can use all
widths through 2ar, without computing a common multiple. The same
list of steps works for every test function and every starting offset.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- Use each positive width at most U exactly once. -/
noncomputable def widthSteps (U : ℕ) : List ℕ := (Ioc 0 U).toList

theorem widthSteps_sum (U : ℕ) : (widthSteps U).sum = U * (U+1) / 2 := by
  have h := sum_range_id_mul_two (U+1)
  rw [← sum_range_add_sum_Ico _ (Nat.le_add_left 1 U), sum_range_one, zero_add,
    Nat.add_sub_cancel] at h
  have he : Ioc 0 U = Ico 1 (U+1) := by ext; simp; omega
  rw [widthSteps, sum_toList, he, Nat.mul_comm U (U+1), ← h, Nat.mul_div_cancel _ (by decide)]

/-- Averages commute with translation of the argument. -/
theorem pairMean_shift (s : List ℕ) (f : ℕ → ℝ) (k t : ℕ) :
    pairMean s (fun x => f (k+x)) t = pairMean s f (k+t) := by
  induction s generalizing t with
  | nil => rfl
  | cons u us ih => simp only [pairMean, ih, Nat.add_assoc]

/-- Both sets of parity differences vanish under the very same averaging rule. -/
theorem combinedWave_mean (m a r d e t : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (he : d < e) (hg : e ≤ 2*r) :
    pairMean (widthSteps (2*a*r)) (combinedWave m a r d e) t = 0 := by
  let s := widthSteps (2*a*r)
  have zero (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) (hu' : u ≤ 2*a*r) (hv' : v ≤ 2*a*r) :
      pairMean s (parityGap u v) t = 0 :=
    pairMean_parityGap s u v t hu hv (by simp [s, widthSteps]; exact ⟨hu,hu'⟩)
      (by simp [s, widthSteps]; exact ⟨hv,hv'⟩)
  change pairMean s (fun x => oldWave m a r x + copyWave m a d e x) t = 0
  rw [pairMean_add]
  suffices hold : pairMean s (oldWave m a r) t = 0 by
    rw [hold, zero_add]
    unfold copyWave
    rw [pairMean_const_mul]
    have hb : a*e ≤ 2*a*r := by
      rw [Nat.mul_assoc, Nat.mul_left_comm]
      exact Nat.mul_le_mul_left a hg
    rw [zero _ _ (Nat.mul_pos ha (hd.trans he.le)) (Nat.mul_pos ha hd)
      hb ((Nat.mul_le_mul_left a he.le).trans hb), mul_zero]
  unfold oldWave
  rw [pairMean_neg, pairMean_sum, neg_eq_zero]
  refine sum_eq_zero fun q hq => ?_
  rw [pairMean_const_mul, pairMean_sum]
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun i hi => ?_
  have hq' := ha.trans (mem_Ico.mp hq).1
  obtain ⟨hi₀,hi₁⟩ := mem_Ioc.mp hi
  have hu : q+1 ≤ 2*a := (mem_Ico.mp hq).2
  rw [pairMean_const_mul, zero _ _ (Nat.mul_pos hq' hi₀) (Nat.mul_pos (Nat.succ_pos _) hi₀)
    (Nat.mul_le_mul ((Nat.le_succ _).trans hu) hi₁) (Nat.mul_le_mul hu hi₁), mul_zero]

/-- Freeze the row set and translate only the argument of the coefficient. -/
noncomputable def translateReading (m a r d e : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 (m^2/(a*e)), combinedWave m a r d e (m^2/j+x) * (f j - f (j-1))

theorem translateReading_zero (m a r d e : ℕ) (hm : 1 ≤ m) (ha : 1 ≤ a) (hr : 1 ≤ r)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*d) (f : ℕ → ℝ) (hf : f 0 = 0) :
    translateReading m a r d e f 0 = secondReading m a r d e f := by
  rw [secondReading_rows m a r d e hm ha hr hd he hg f hf]
  rfl

theorem translateReading_mean (m a r d e t : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (he : d < e) (hg : e ≤ 2*r) (f : ℕ → ℝ) :
    pairMean (widthSteps (2*a*r)) (translateReading m a r d e f) t = 0 := by
  unfold translateReading
  rw [pairMean_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [pairMean_mul_const, pairMean_shift, combinedWave_mean m a r d e _ ha hd he hg, zero_mul]

end PrimeGeometry.Layers
