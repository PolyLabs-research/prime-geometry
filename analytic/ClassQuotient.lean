module

public import ClassCut

/-!
# The endpoint as alternating quotient samples

Each increment above the cut occurs in the first ⌊m²/(u·j)⌋ samples.
Their alternating signs retain exactly the increments with odd multiplicity.
The strict cutoff u·q < A ensures every sample reaches the common endpoint.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem twice_signs (t : ℕ) :
    2 * ∑ q ∈ Ioc 0 t, (-1:ℝ)^(q+1) = 1 - (-1:ℝ)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le t), mul_add, ih, pow_succ, pow_succ]
    ring

private theorem odd_signs (k t : ℕ) (h : k ≤ t) (x : ℝ) :
    (if Odd k then x else 0) =
      ∑ q ∈ Ioc 0 t, if q ≤ k then (-1:ℝ)^(q+1) * x else 0 := by
  have hs : (Ioc 0 t).filter (fun q => q ≤ k) = Ioc 0 k := by
    ext q
    simp only [mem_filter, mem_Ioc]
    omega
  rw [← sum_filter, hs, ← sum_mul]
  have hsum := twice_signs k
  by_cases hk : Odd k
  · rw [hk.neg_one_pow] at hsum
    rw [ite_eq_left hk, show (∑ q ∈ Ioc 0 k, (-1:ℝ)^(q+1)) = 1 by linarith, one_mul]
  · rw [(Nat.not_odd_iff_even.mp hk).neg_one_pow] at hsum
    rw [ite_eq_right hk, show (∑ q ∈ Ioc 0 k, (-1:ℝ)^(q+1)) = 0 by linarith, zero_mul]

private theorem increments_above (v n q : ℕ) (hq : 0 < q) (hv : v ≤ n/q) :
    (∑ j ∈ Ioc v n, if q ≤ n/j then (-1:ℝ)^(q+1) * (thetaError j - thetaError (j-1))
      else 0) = (-1:ℝ)^(q+1) * (thetaError (n/q) - thetaError v) := by
  have hs : (Ioc v n).filter (fun j => q ≤ n/j) = Ioc v (n/q) := by
    ext j
    simp only [mem_filter, mem_Ioc]
    by_cases hj : v < j
    · have hj' : 0 < j := (Nat.zero_le _).trans_lt hj
      rw [Nat.le_div_iff_mul_le hj', mul_comm q j, ← Nat.le_div_iff_mul_le hq]
      have := Nat.div_le_self n q
      omega
    · simp [hj]
  rw [← sum_filter, hs, ← mul_sum]
  congr 1
  generalize n/q = b at hv ⊢
  induction b, hv using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ioc_succ_top hb, ih, Nat.add_sub_cancel]
    ring

/-- Every width has a finite signed formula with one sample for each
strictly positive multiple of u below A, plus the signed common endpoint. -/
theorem classEndpoint_quotient (m A u : ℕ) (hu : 1 ≤ u) (hA : 1 ≤ A) :
    let t := (A-1)/u
    classEndpoint m A u = (-1:ℝ)^t * thetaError (m^2/A) +
      2 * ∑ q ∈ Ioc 0 t, (-1:ℝ)^(q+1) * thetaError (m^2/(u*q)) := by
  intro t
  have hs : (∑ j ∈ Ioc (m^2/A) (m^2/u),
      if Odd (m^2/u/j) then thetaError j - thetaError (j-1) else 0) =
      ∑ q ∈ Ioc 0 t, (-1:ℝ)^(q+1) * (thetaError (m^2/(u*q)) - thetaError (m^2/A)) := by
    calc
      _ = ∑ j ∈ Ioc (m^2/A) (m^2/u), ∑ q ∈ Ioc 0 t,
          if q ≤ m^2/u/j then (-1:ℝ)^(q+1) * (thetaError j - thetaError (j-1)) else 0 := by
        refine sum_congr rfl fun j hj => odd_signs _ _ ?_ _
        have hj' := (mem_Ioc.mp hj).1
        have hj₀ := (Nat.zero_le _).trans_lt hj'
        have hlt : m^2/j < A := by
          rw [Nat.div_lt_iff_lt_mul hj₀, Nat.mul_comm]
          exact (Nat.div_lt_iff_lt_mul hA).mp hj'
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm u j, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right (Nat.le_sub_one_of_lt hlt)
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun q hq => ?_
        obtain ⟨hq₀, hqt⟩ := mem_Ioc.mp hq
        have hle : u*q ≤ A := by
          rw [Nat.mul_comm]
          exact ((Nat.le_div_iff_mul_le hu).mp hqt).trans (Nat.sub_le _ _)
        rw [← Nat.div_div_eq_div_mul]
        apply increments_above _ _ _ hq₀
        rw [Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_left hle (Nat.mul_pos hu hq₀)
  rw [classEndpoint, hs]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [← mul_assoc 2 _ (thetaError (m^2/A)), twice_signs]
  ring

end PrimeGeometry.Layers
