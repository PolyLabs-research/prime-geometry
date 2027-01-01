module

public import ShiftDefs

/-!
# Moving a fixed group of bands to smaller heights

The alternating transform passes through the band endpoints when
the weights stay fixed. Combining its dilations up to depth r then
cancels the copies with indices 2 through r exactly.
-/

public section

namespace PrimeGeometry.Layers

open Finset

/-- Freeze the weights before interchanging the alternating transform
and the sum over bands. -/
theorem alt_frozenBand (m a n : ℕ) :
    alt n (frozenBand m a thetaError) =
      frozenBand m a (fun j => alt j thetaError) n := by
  have hz : thetaError 0 = 0 := by simp [thetaError, Chebyshev.theta_zero]
  rw [alt_eq]
  simp only [frozenBand, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← alt_eq n (fun j => bandWeight m q * bandDiff thetaError j q),
    alt_const_mul]
  unfold bandDiff
  rw [alt_sub]
  simp only [alt_div thetaError hz]

private theorem extract_shift (f : ℕ → ℝ) (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∑ i ∈ range n, depthWeight r (i+1) * f (n/(i+1)) =
      f n + ∑ d ∈ Ioc r n, depthWeight r d * f (n/d) := by
  obtain ⟨_,_,h⟩ := depthWeight_bound
  obtain ⟨h₁,hb,_⟩ := h r hr
  rw [← sum_range_add_sum_Ico _ hn, sum_range_one, Nat.zero_add, h₁, Nat.div_one, one_mul]
  congr 1
  rw [sum_Ico_add' (fun d => depthWeight r d * f (n/d)) 1 n 1,
    show Ico (1+1) (n+1) = Ioc 1 n by ext; simp; omega]
  symm
  refine sum_subset (Ioc_subset_Ioc_left hr) ?_
  intro d hd hd'
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hd
  have hdr : d ≤ r := le_of_not_gt fun h => hd' (mem_Ioc.mpr ⟨h,hhi⟩)
  rw [hb d hlo hdr, zero_mul]

/-- The difference between a group and its shifted copy is a weighted
sum of alternating transforms at strictly positive denominator indices. -/
theorem frozenBand_shift_identity (m a r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    bandTotal m a (2*a) thetaError - shiftedBand m a r thetaError =
      ∑ d ∈ Ioc 0 r, removalWeight d * alt (m^2/d) (frozenBand m a thetaError) := by
  rw [← frozenBand_square, shiftedBand, sub_neg_eq_add,
    ← extract_shift _ _ _ (Nat.one_le_pow 2 m hm) hr]
  simp only [depthWeight, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← mul_sum, alt_at_multiple _ _ _ (mem_Ioc.mp hd).1]

end PrimeGeometry.Layers
