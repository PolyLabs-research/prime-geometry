module

public import FrontInterval
public import FrontWeight

/-!
# Moving the entire first interval past the second denominator

The first reading has only one coefficient. Replace its two endpoints
by the alternating series of smaller copies, leaving the other rows
of this group unchanged. All inputs are now at or below m²/(ae).
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- Keep the original coefficient on every row from the second copy onwards. -/
noncomputable def afterSecond (m a r e : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Ioc 0 (m^2/(a*e)), shiftWeight m a r (m^2/j) * (f j - f (j-1))

/-- The replacement for the first interval begins at half the height.
Here a is the first group start at the original m. -/
noncomputable def frontCopies (m a d e : ℕ) (f : ℕ → ℝ) : ℝ :=
  -∑ i ∈ Ico 1 (m^2), (-1:ℝ)^i * (removalWeight d * removalWeight (5 * overlapLevel m) *
    (f (m^2/(i+1)/(a*d)) - f (m^2/(i+1)/(a*e))))

noncomputable def secondReading (m a r d e : ℕ) (f : ℕ → ℝ) : ℝ :=
  afterSecond m a r e f + frontCopies m a d e f

theorem shiftedBand_split (m a r d e : ℕ) (ha : 1 ≤ a) (hp : FrontPair r d e) :
    shiftedBand m a r thetaError =
      afterSecond m a r e thetaError + frontReading m a r d e := by
  have hd := hp.1
  have he := hp.2.1
  have had := Nat.mul_pos ha (by omega : 0 < d)
  have hs := Nat.div_le_div_left (a := m^2) (Nat.mul_le_mul_left a he.le) had
  rw [shiftedBand_rows _ _ _ ha, afterSecond, frontReading, sum_Ioc_consecutive _
    (Nat.zero_le _) hs]
  symm
  refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self _ _)) ?_
  intro j hj hj'
  have hpos := (mem_Ioc.mp hj).1
  have hx : m^2/(a*d) < j :=
    lt_of_not_ge fun h => hj' (mem_Ioc.mpr ⟨hpos, h⟩)
  have hu : m^2/j < a*d := by
    rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul had).mp hx
  have hz : shiftWeight m a r (m^2/j) = 0 := by
    unfold shiftWeight
    rw [neg_eq_zero]
    refine sum_eq_zero fun i hi => ?_
    have hi' := (mem_Ioc.mp hi).1
    by_cases h : i < d
    · rw [hp.2.2.2.2.1 i hi' h, zero_mul]
    · have hlo : m^2/j/i < a := (Nat.div_lt_iff_lt_mul (by omega : 0 < i)).mpr
        (hu.trans_le (Nat.mul_le_mul_left _ (by omega)))
      rw [ite_eq_right (fun h' => hlo.not_ge (mem_Ico.mp h').1), mul_zero]
  rw [hz, zero_mul]

/-- Any two tables agreeing through the second endpoint give the same answer. -/
theorem secondReading_congr (m a r d e : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (he : d < e) (hg : e ≤ 2*d) (f g : ℕ → ℝ)
    (h : ∀ j, j ≤ m^2/(a*e) → f j = g j) :
    secondReading m a r d e f = secondReading m a r d e g := by
  have hpos := Nat.mul_pos ha (hd.trans he.le)
  unfold secondReading afterSecond frontCopies
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hl := (mem_Ioc.mp hj).2
    rw [h _ hl, h _ ((Nat.sub_le j 1).trans hl)]
  · refine congrArg Neg.neg (sum_congr rfl fun i hi => ?_)
    have hi' := (mem_Ico.mp hi).1
    have h₁ : a*e ≤ (i+1)*(a*d) := by
      calc
        _ ≤ a*(2*d) := Nat.mul_le_mul_left _ hg
        _ = 2*(a*d) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have h₂ := h₁.trans (Nat.mul_le_mul_left (i+1) (Nat.mul_le_mul_left a he.le))
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul (m^2) (i+1) (a*e),
      h _ (Nat.div_le_div_left h₁ hpos), h _ (Nat.div_le_div_left h₂ hpos)]

/-- The error in replacing the first interval is precisely the
alternating difference of the two endpoint errors. -/
theorem front_remainder (m a r d e : ℕ) (hm : 1 ≤ m) (ha : 1 ≤ a)
    (hp : FrontPair r d e)
    (hf : frontReading m a r d e = removalWeight d * removalWeight (5 * overlapLevel m) *
      (thetaError (m^2/(a*d)) - thetaError (m^2/(a*e)))) :
    shiftedBand m a r thetaError - secondReading m a r d e thetaError =
      removalWeight d * removalWeight (5 * overlapLevel m) *
        (alt (m^2/(a*d)) thetaError - alt (m^2/(a*e)) thetaError) := by
  let w := removalWeight d * removalWeight (5 * overlapLevel m)
  have hz : thetaError 0 = 0 := by simp [thetaError, Chebyshev.theta_zero]
  rw [shiftedBand_split _ _ _ _ _ ha hp, secondReading, add_sub_add_left_eq_sub, hf,
    frontCopies, sub_neg_eq_add]
  change w * _ + _ = w * _
  rw [← alt_div thetaError hz, ← alt_div thetaError hz, ← alt_sub, ← alt_const_mul, alt_eq,
    ← sum_range_add_sum_Ico _ (Nat.one_le_pow 2 m hm), sum_range_one]
  simp only [pow_zero, zero_add, Nat.div_one, one_mul, w]

end PrimeGeometry.Layers
