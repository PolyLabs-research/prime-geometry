module

public import UpperWeights

/-!
# Keeping signs inside a group of widths

At one common offset we can sum signed contributions by any key.
Merging groups can only reduce the cost. Cauchy–Schwarz also gives
an estimate using the sum of squares of the signed group totals.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- One magnitude per distinct key, after adding the signed contributions. -/
noncomputable def groupCost (U : ℕ) (key : ℕ → ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ (Ioc 0 U).image key, |∑ u ∈ (Ioc 0 U).filter (fun u => key u = k), g u|

private theorem group_triangle (s : Finset ℕ) (key : ℕ → ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ s.image key, |∑ u ∈ s.filter (fun u => key u = k), g u|) ≤ ∑ u ∈ s, |g u| := by
  refine (sum_le_sum fun k _ => abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem key) _

/-- Grouping lies between the fully signed total and charging every width. -/
theorem groupCost_bounds (U : ℕ) (key : ℕ → ℕ) (g : ℕ → ℝ) :
    |∑ u ∈ Ioc 0 U, g u| ≤ groupCost U key g ∧
      groupCost U key g ≤ ∑ u ∈ Ioc 0 U, |g u| := by
  refine ⟨?_, group_triangle _ key g⟩
  rw [← sum_fiberwise_of_maps_to (s := Ioc 0 U) (fun _ => mem_image_of_mem key) g]
  exact abs_sum_le_sum_abs _ _

/-- The sum of squares controls the cost with a factor counting only the distinct keys. -/
theorem groupCost_energy (U : ℕ) (key : ℕ → ℕ) (g : ℕ → ℝ) :
    (groupCost U key g)^2 ≤ (((Ioc 0 U).image key).card : ℝ) *
      (∑ k ∈ (Ioc 0 U).image key, (∑ u ∈ (Ioc 0 U).filter (fun u => key u = k), g u)^2) := by
  simpa only [groupCost, one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] using
    sum_mul_sq_le_sq_mul_sq ((Ioc 0 U).image key) (fun _ => (1:ℝ))
      (fun k => |∑ u ∈ (Ioc 0 U).filter (fun u => key u = k), g u|)

/-- Merging the old groups according to f can only reduce the cost. -/
theorem groupCost_le_of_refines (U : ℕ) (f k : ℕ → ℕ) (g : ℕ → ℝ) :
    groupCost U (fun u => f (k u)) g ≤ groupCost U k g := by
  let s := Ioc 0 U
  refine le_of_eq_of_le ?_ (group_triangle (s.image k) f
    (fun i => ∑ u ∈ s.filter (fun u => k u = i), g u))
  unfold groupCost
  rw [image_image]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_fiberwise_eq_sum_filter]
  have he : s.filter (fun u => f (k u) = i) =
      s.filter (fun u => k u ∈ (s.image k).filter (fun j => f j = i)) := by
    ext u
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,mem_image_of_mem k h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [show Ioc 0 U = s by rfl, he]

end PrimeGeometry.Layers
