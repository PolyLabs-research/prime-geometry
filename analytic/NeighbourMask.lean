module

public import OverlapWeight

/-!
# Discrepancy of the weights on neighbouring quotient bands

The basic mask has period 120 and its prefix sums range from −6 to 5.
Repeating each value r times stretches this range to [−6r, 5r].
Subtracting endpoints gives an interval bound of 11r, sharp even for
four consecutive blocks of length r. This controls the combined weight
on any quotient interval independently of its length.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private def maskPrefix (n : ℕ) : ℤ := ∑ q ∈ range n, overlapMask q

private theorem prefix_period : Function.Periodic maskPrefix 120 := by
  intro n
  unfold maskPrefix
  rw [add_comm n, sum_range_add, overlapMask_sum, zero_add]
  exact sum_congr rfl fun q _ => by rw [add_comm, overlapMask_period]

private theorem prefix_check : ∀ n : Fin 120, -6 ≤ maskPrefix n ∧ maskPrefix n ≤ 5 := by
  decide +kernel

private theorem prefix_bounds (n : ℕ) : -6 ≤ maskPrefix n ∧ maskPrefix n ≤ 5 := by
  have he : maskPrefix n = maskPrefix (n%120) :=
    (congrArg maskPrefix (Nat.mod_add_div' n 120).symm).trans (prefix_period.nat_mul _ _)
  rw [he]
  exact prefix_check ⟨_, Nat.mod_lt n (by decide)⟩

private theorem stretch_add (r n d : ℕ) (hr : 0 < r) (hd : d ≤ r) :
    ∑ q ∈ range (r*n+d), overlapMask (q/r) =
      ∑ q ∈ range (r*n), overlapMask (q/r) + (d:ℤ) * overlapMask n := by
  rw [sum_range_add]
  congr 1
  calc
    _ = ∑ _q ∈ range d, overlapMask n := by
      refine sum_congr rfl fun q hq => ?_
      rw [Nat.mul_add_div hr, Nat.div_eq_of_lt ((mem_range.mp hq).trans_le hd), add_zero]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

private theorem stretch_full (r n : ℕ) (hr : 0 < r) :
    ∑ q ∈ range (r*n), overlapMask (q/r) = (r:ℤ) * maskPrefix n := by
  induction n with
  | zero => simp [maskPrefix]
  | succ n ih =>
    rw [Nat.mul_succ, stretch_add _ _ _ hr le_rfl, ih, ← mul_add]
    simp only [maskPrefix, sum_range_succ]

/-- At an incomplete block, interpolate between the two neighbouring
complete prefix sums. -/
theorem overlapMask_prefix_bounds (r n : ℕ) (hr : 0 < r) :
    -6 * (r:ℤ) ≤ ∑ q ∈ range n, overlapMask (q/r) ∧
      ∑ q ∈ range n, overlapMask (q/r) ≤ 5 * (r:ℤ) := by
  have hd := Nat.mod_lt n hr
  have ha : 0 ≤ (r:ℤ) - ↑(n%r) := by omega
  have hb : 0 ≤ (↑(n%r) : ℤ) := by positivity
  have he : ∑ q ∈ range n, overlapMask (q/r) =
      ((r:ℤ) - ↑(n%r)) * maskPrefix (n/r) + (↑(n%r):ℤ) * maskPrefix (n/r+1) := by
    conv_lhs => rw [← Nat.div_add_mod n r]
    rw [stretch_add r _ _ hr hd.le, stretch_full r _ hr]
    simp only [maskPrefix, sum_range_succ]
    ring
  rw [he]
  obtain ⟨h₁,h₂⟩ := prefix_bounds (n/r)
  obtain ⟨h₃,h₄⟩ := prefix_bounds (n/r+1)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₃ hb]
  · linarith only [mul_le_mul_of_nonneg_left h₂ ha, mul_le_mul_of_nonneg_left h₄ hb]

/-- The discrepancy is at most eleven copies of the stretch factor. -/
theorem overlapMask_discrepancy (r a b : ℕ) (hr : 0 < r) :
    |∑ q ∈ Ico a b, overlapMask (q/r)| ≤ 11 * (r:ℤ) := by
  rcases le_total a b with h|h
  · rw [abs_le]
    have he := sum_range_add_sum_Ico (fun q => overlapMask (q/r)) h
    constructor <;> linarith only [he, overlapMask_prefix_bounds r a hr,
      overlapMask_prefix_bounds r b hr]
  · rw [Ico_eq_empty_of_le h, sum_empty, abs_zero]
    positivity

/-- Equality occurs for every stretch factor, on [60r,64r). -/
theorem overlapMask_discrepancy_sharp (r : ℕ) (hr : 0 < r) :
    ∑ q ∈ Ico (r*60) (r*64), overlapMask (q/r) = 11 * (r:ℤ) := by
  have he := sum_range_add_sum_Ico (fun q => overlapMask (q/r))
    (Nat.mul_le_mul_left r (by decide : 60 ≤ 64))
  rw [stretch_full r _ hr, stretch_full r _ hr, show maskPrefix 60 = -6 by decide +kernel,
    show maskPrefix 64 = 5 by decide +kernel] at he
  linarith

/-- Retain the exact removal costs when the depth is known. -/
theorem rowWeight_discrepancy_cost (k a b : ℕ) :
    |∑ q ∈ Ico a b, rowWeight (depthWeight k) q| ≤
      ∑ r ∈ Ioc 0 k, |removalWeight r| * (11 * (r:ℝ)) := by
  simp only [rowWeight_eq]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  rw [← mul_sum, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Int.cast_sum, ← Int.cast_abs]
  exact_mod_cast overlapMask_discrepancy r a b (mem_Ioc.mp hr).1

/-- Summing the scaled bounds costs at most 11k times the total removal cost. -/
theorem rowWeight_discrepancy (k a b : ℕ) (hk : 1 ≤ k) :
    |∑ q ∈ Ico a b, rowWeight (depthWeight k) q| ≤ 11 * (k:ℝ)^3 := by
  refine (rowWeight_discrepancy_cost k a b).trans ?_
  calc
    _ ≤ ∑ r ∈ Ioc 0 k, |removalWeight r| * (11 * (k:ℝ)) := by
      refine sum_le_sum fun r hr => ?_
      gcongr
      exact (mem_Ioc.mp hr).2
    _ ≤ (k:ℝ)^2 * (11 * k) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (totalCost_le k hk) (by positivity)
    _ = _ := by ring

end PrimeGeometry.Layers
