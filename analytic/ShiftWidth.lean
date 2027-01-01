module

public import ShiftDefs

/-!
# Two clipped intervals per denominator

At a fixed denominator d the weight is −1 from 3d to 4d and +2
from 4d to 5d, with the upper endpoints excluded. Intersect each
piece with the group before telescoping the differences. Only two
endpoint values on each nonempty intersection are needed.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem clip_weight (a q : ℕ) (hq : q < 2*a) (b : ℕ → ℝ) (z : ℝ) :
    rowWeight b q * z = ∑ d ∈ Ioc 0 (2*a), b d *
      (2 * (if 4*d ≤ q ∧ q < 5*d then z else 0) -
           (if 3*d ≤ q ∧ q < 4*d then z else 0)) := by
  have hs : Ioc (q/5) (q/3) = (Ioc 0 (2*a)).filter (fun d => 3*d ≤ q ∧ q < 5*d) := by
    ext d
    simp only [mem_Ioc, mem_filter]
    omega
  rw [rowWeight, hs, sum_filter, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  split_ifs <;> first | omega | ring

private theorem clip_bound (a n i j : ℕ) (f : ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ q : ℕ, a ≤ q → |f (n/q)| ≤ B) :
    |∑ q ∈ Ico a (2*a), if i ≤ q ∧ q < j then bandDiff f n q else 0| ≤ 2 * B := by
  have hs : (Ico a (2*a)).filter (fun q => i ≤ q ∧ q < j) = Ico (max a i) (min (2*a) j) := by
    ext q
    simp only [mem_Ico, mem_filter, max_le_iff, lt_min_iff]
    tauto
  rw [← sum_filter, hs]
  by_cases hi : max a i ≤ min (2*a) j
  · have he : ∑ q ∈ Ico (max a i) (min (2*a) j), bandDiff f n q =
        f (n / max a i) - f (n / min (2*a) j) := by
      simpa only [neg_sub_neg, bandDiff] using sum_Ico_sub (fun q => -f (n/q)) hi
    rw [he, two_mul B]
    exact (abs_sub _ _).trans (add_le_add (h _ (le_max_left a i))
      (h _ ((le_max_left a i).trans hi)))
  · rw [Ico_eq_empty (by omega : ¬max a i < min (2*a) j), sum_empty, abs_zero]
    positivity

/-- The two clipped pieces at d cost at most 2B and 4B respectively. -/
theorem frozenBand_bound_six (m a n : ℕ) (f : ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ q : ℕ, a ≤ q → |f (n/q)| ≤ B) :
    |frozenBand m a f n| ≤ 6 * (∑ d ∈ Ioc 0 (2*a), |depthWeight (overlapCut m) d|) * B := by
  let b := depthWeight (overlapCut m)
  have he : frozenBand m a f n = ∑ q ∈ Ico a (2*a), ∑ d ∈ Ioc 0 (2*a), b d *
      (2 * (if 4*d ≤ q ∧ q < 5*d then bandDiff f n q else 0) -
           (if 3*d ≤ q ∧ q < 4*d then bandDiff f n q else 0)) :=
    sum_congr rfl fun q hq => clip_weight a q (mem_Ico.mp hq).2 b _
  rw [he, sum_comm, mul_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, abs_mul]
  calc
    _ ≤ |b d| * (6*B) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith only [clip_bound a n (4*d) (5*d) f hb h, clip_bound a n (3*d) (4*d) f hb h]
    _ = _ := by unfold b; ring

end PrimeGeometry.Layers
