module

public import CommonCentre

/-!
# Cut the signed row reading at the common endpoint

The half-period sum differs from the full alternating estimate by an
endpoint and the odd-quotient rows beyond it. The latter are absent
for widths at least A. They make one interval for A/2 ≤ u ≤ A.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- What is left after extracting the full alternating sum at width u. -/
noncomputable def classEndpoint (m A u : ℕ) : ℝ :=
  thetaError (m^2/A) + 2 * ∑ j ∈ Ioc (m^2/A) (m^2/u),
    if Odd (m^2/u/j) then thetaError j - thetaError (j-1) else 0

private theorem increments (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ Ioc a b, (thetaError j - thetaError (j-1)) = thetaError b - thetaError a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ioc_succ_top hb, ih, Nat.add_sub_cancel]
    ring

private theorem odd_cut (v n : ℕ) :
    (∑ j ∈ Ioc 0 v, if Odd (n/j) then thetaError j - thetaError (j-1) else 0) +
      (∑ j ∈ Ioc v n, if Odd (n/j) then thetaError j - thetaError (j-1) else 0) =
        alt n thetaError := by
  rw [alt_rows _ (by simp [thetaError, Chebyshev.theta_zero])]
  rcases le_total v n with hv | hv
  · exact sum_Ioc_consecutive _ (Nat.zero_le _) hv
  rw [Ioc_eq_empty_of_le hv, sum_empty, add_zero]
  symm
  refine sum_subset (Ioc_subset_Ioc_right hv) ?_
  intro j hj hn
  have hj' : n < j := by
    simp only [mem_Ioc] at hj hn
    omega
  simp [Nat.div_eq_of_lt hj']

/-- Separate each half-period total into the common-cut term and a
complete alternating sum, without a restriction on the width. -/
theorem halfRun_cut (m a r d e u : ℕ) (ha : 1 ≤ a) (he : 1 ≤ e) (hu : 1 ≤ u)
    (hm : a*e ≤ m^2+1) :
    fullRun m a r d e u u 0 = mergedWidth m a r d e u *
      (classEndpoint m (a*e) u - 2 * alt (m^2/u) thetaError) := by
  rw [halfRun_rows m a r d e u ha he hu hm]
  congr 1
  let v := m^2/(a*e)
  have h₀ : thetaError 0 = 0 := by simp [thetaError, Chebyshev.theta_zero]
  have hs : (∑ j ∈ Ioc 0 v, (-1:ℝ)^(m^2/j/u) * (thetaError j - thetaError (j-1))) =
      (∑ j ∈ Ioc 0 v, (thetaError j - thetaError (j-1))) -
        2 * ∑ j ∈ Ioc 0 v, if Odd (m^2/u/j) then thetaError j - thetaError (j-1) else 0 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm j u, ← Nat.div_div_eq_div_mul]
    by_cases h : Odd (m^2/u/j)
    · rw [ite_eq_left h, h.neg_one_pow]
      ring
    · rw [ite_eq_right h, (Nat.not_odd_iff_even.mp h).neg_one_pow]
      ring
  rw [hs, increments 0 v (Nat.zero_le _), h₀, classEndpoint, ← odd_cut v (m^2/u)]
  unfold v
  ring

/-- For every width above the cut there is only one endpoint. -/
theorem classEndpoint_high (m A u : ℕ) (hA : 1 ≤ A) (h : A ≤ u) :
    classEndpoint m A u = thetaError (m^2/A) := by
  simp [classEndpoint, Ioc_eq_empty_of_le (Nat.div_le_div_left h hA : m^2/u ≤ m^2/A)]

/-- On the next range the odd-quotient rows form exactly one interval. -/
theorem classEndpoint_middle (m A u : ℕ) (hu : 1 ≤ u) (h : u ≤ A) (h' : A ≤ 2*u) :
    classEndpoint m A u = 2 * thetaError (m^2/u) - thetaError (m^2/A) := by
  have hv : m^2/A ≤ m^2/u := Nat.div_le_div_left h hu
  have hs : (∑ j ∈ Ioc (m^2/A) (m^2/u),
      if Odd (m^2/u/j) then thetaError j - thetaError (j-1) else 0) =
      thetaError (m^2/u) - thetaError (m^2/A) := by
    rw [← increments _ _ hv]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hj
    have hj' : 0 < j := (Nat.zero_le _).trans_lt hl
    have ht : m^2/u/2 < j := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm u 2]
      exact (Nat.div_le_div_left h' (hu.trans h)).trans_lt hl
    have hb := Nat.div_pos hr hj'
    have ht' : m^2/u/j < 2 := by
      rw [Nat.div_lt_iff_lt_mul hj', Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp ht
    have he : m^2/u/j = 1 := by omega
    simp [he]
  rw [classEndpoint, hs]
  ring

end PrimeGeometry.Layers
