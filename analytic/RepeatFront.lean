module

public import ClassTest

/-!
# Extending the inner sum up to the common endpoint

For a test function supported strictly below the endpoint, the first
surviving row has just one possible contribution after the old cutoff.
That contribution is exactly the correction in the width form.
-/

public section

namespace PrimeGeometry.Layers

open Finset

/-- The first surviving row supplies the correction, so the inner sums
may both run to the common endpoint. -/
theorem repeat_front (m a r d e : ℕ) (g : ℕ → ℝ) (ha : a = 15 * overlapLevel m)
    (hde : FrontPair r d e) (hg : e ≤ 2*r) (hgap : a*e ≤ (a+1)*d)
    (hz : ∀ x : ℕ, a*e ≤ x → g x = 0) :
    widthForm m a r d e g = -(∑ q ∈ Ico a (2*a), bandWeight m q *
      ((∑ i ∈ Ioc 0 (a*e), removalWeight i * g (q*i)) -
        ∑ i ∈ Ioc 0 (a*e), removalWeight i * g ((q+1)*i))) := by
  obtain ⟨hd,he,_,_,h₁,h₂⟩ := hde
  have ha' : 1 ≤ a := by unfold overlapLevel at ha; omega
  have he' : e ≤ a*e := Nat.le_mul_of_pos_left _ ha'
  let v := fun q i : ℕ => removalWeight i * (g (q*i) - g ((q+1)*i))
  have ht (q : ℕ) (hq : a ≤ q) : ∑ i ∈ Ioc r (a*e), v q i = v q d := by
    refine sum_eq_single_of_mem d (mem_Ioc.mpr ⟨hd,he.le.trans he'⟩) ?_
    intro i hi hne
    obtain ⟨hi,_⟩ := mem_Ioc.mp hi
    unfold v
    by_cases h : e ≤ i
    · rw [hz _ (Nat.mul_le_mul hq h), hz _ (Nat.mul_le_mul (by omega) h), sub_self, mul_zero]
    have hw : depthWeight r i = 0 := by
      rcases lt_or_gt_of_ne hne with hl|hl
      · exact h₁ i hi hl
      · exact h₂ i hl (by omega)
    rw [depthWeight_window _ _ hi (by omega), neg_eq_zero] at hw
    rw [hw,zero_mul]
  have hd' : (∑ q ∈ Ico a (2*a), bandWeight m q * v q d) =
      removalWeight (5 * overlapLevel m) * (removalWeight d * g (a*d)) := by
    rw [sum_eq_single_of_mem a (mem_Ico.mpr ⟨le_rfl,by omega⟩)]
    · have hw : bandWeight m a = removalWeight (5 * overlapLevel m) := ha ▸ first_band_weight m
      simp [v,hw,hz _ hgap]
    · intro q hq hne
      have hq' : a+1 ≤ q := by have := (mem_Ico.mp hq).1; omega
      unfold v
      rw [hz _ (hgap.trans (Nat.mul_le_mul_right _ hq')),
        hz _ (hgap.trans (Nat.mul_le_mul_right _ (by omega))), sub_self, mul_zero, mul_zero]
  have hs (q : ℕ) (hq : q ∈ Ico a (2*a)) :
      bandWeight m q * ((∑ i ∈ Ioc 0 (a*e), removalWeight i * g (q*i)) -
        ∑ i ∈ Ioc 0 (a*e), removalWeight i * g ((q+1)*i)) =
        bandWeight m q * (∑ i ∈ Ioc 0 r, v q i) + bandWeight m q * v q d := by
    rw [← sum_sub_distrib]
    simp only [← mul_sub]
    rw [← sum_Ioc_consecutive (v q) (Nat.zero_le r) (by omega : r ≤ a*e),
      ht q (mem_Ico.mp hq).1,mul_add]
  rw [sum_congr rfl hs, sum_add_distrib, hd', widthForm, hz _ le_rfl]
  unfold v
  ring

end PrimeGeometry.Layers
