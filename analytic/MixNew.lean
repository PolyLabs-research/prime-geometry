module

public import MixDefs

/-!
# The row weight contributed by the relocated interval

At an endpoint k, a row j appears in the first ⌊n/j/k⌋ copies.
Their alternating signs leave just the parity of this count.
Above ⌊n/u⌋, where k ≤ u ≤ 2k, the first copy is alone.
Removing it leaves the difference of the two parities below that cutoff.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem endpoint_split (n k u : ℕ) (hk : 1 ≤ k) (hu : k ≤ u)
    (hg : u ≤ 2*k) (f : ℕ → ℝ) (hf : f 0 = 0) :
    alt (n/k) f =
      (∑ j ∈ Ioc 0 (n/u), (↑(n/j/k % 2) : ℝ) * (f j - f (j-1))) +
      (f (n/k) - f (n/u)) := by
  have hle : n/u ≤ n/k := Nat.div_le_div_left hu hk
  rw [alt_rows f hf, ← sum_Ioc_consecutive _ (Nat.zero_le _) hle]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm k j, ← Nat.div_div_eq_div_mul]
    by_cases h : Odd (n/j/k)
    · simp [h, Nat.odd_iff.mp h]
    · simp [h, Nat.not_odd_iff.mp h]
  · calc
      _ = ∑ j ∈ Ioc (n/u) (n/k), (f j - f (j-1)) := by
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
        have hj₀ := (Nat.zero_le _).trans_lt h₁
        have h₃ : n/j < u := by
          rw [Nat.div_lt_iff_lt_mul hj₀, Nat.mul_comm]
          exact (Nat.div_lt_iff_lt_mul (hk.trans hu)).mp h₁
        have h₄ : k ≤ n/j := by
          rw [Nat.le_div_iff_mul_le hj₀, Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hk).mp h₂
        have h₅ : n/j/k = 1 := by
          have ha : n/j/k < 2 := (Nat.div_lt_iff_lt_mul hk).mpr (h₃.trans_le hg)
          have hb := Nat.div_pos h₄ hk
          omega
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm k j, ← Nat.div_div_eq_div_mul, h₅]
        simp
      _ = _ := by
        generalize n/k = v at hle ⊢
        induction v, hle using Nat.le_induction with
        | base => simp
        | succ v hv ih =>
          rw [sum_Ioc_succ_top hv, ih, Nat.add_sub_cancel]
          ring

/-- Every relocated term is charged on rows through the second endpoint.
The difference of parities counts all the copies with their signs. -/
theorem frontCopies_rows (m a d e : ℕ) (hm : 1 ≤ m) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (he : d < e) (hg : e ≤ 2*d) (f : ℕ → ℝ) (hf : f 0 = 0) :
    frontCopies m a d e f = ∑ j ∈ Ioc 0 (m^2/(a*e)),
      copyWave m a d e (m^2/j) * (f j - f (j-1)) := by
  let c := removalWeight d * removalWeight (5 * overlapLevel m)
  have hc : c * (f (m^2/(a*d)) - f (m^2/(a*e))) - frontCopies m a d e f =
      c * (alt (m^2/(a*d)) f - alt (m^2/(a*e)) f) := by
    rw [frontCopies, sub_neg_eq_add, ← alt_div f hf, ← alt_div f hf, ← alt_sub,
      ← alt_const_mul, alt_eq, ← sum_range_add_sum_Ico _ (Nat.one_le_pow 2 m hm), sum_range_one]
    simp only [pow_zero, zero_add, Nat.div_one, one_mul, c]
  have hu := Nat.mul_le_mul_left a he.le
  have hs : a*e ≤ 2*(a*d) := by
    rw [mul_left_comm 2 a d]
    exact Nat.mul_le_mul_left a hg
  have hp : 1 ≤ a*d := Nat.mul_pos ha hd
  rw [endpoint_split _ _ _ hp hu hs f hf,
    endpoint_split _ _ _ (hp.trans hu) le_rfl (by omega) f hf] at hc
  simp only [copyWave, parityGap, mul_assoc, sub_mul, sum_sub_distrib, ← mul_sum]
  unfold c at hc
  linarith only [hc]

end PrimeGeometry.Layers
