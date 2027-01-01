module

public import MixDefs

/-!
# Parity at the endpoints of each quotient interval

For each i the signs on successive multiples of i cancel in pairs.
Thus the sum of depth weights in a quotient interval depends only on
the parity of the two endpoint counts for each i.
-/

public section

namespace PrimeGeometry.Layers

open Finset

/-- A prefix of the depth coefficients counts unpaired multiples at each scale. -/
theorem depthWeight_prefix (r n : ℕ) :
    (∑ d ∈ Ioc 0 n, depthWeight r d) =
      ∑ i ∈ Ioc 0 r, removalWeight i * (↑(n/i % 2) : ℝ) := by
  unfold depthWeight
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum]
  congr 1
  have hp : ∑ d ∈ Ioc 0 n, dilatedSign i d = ∑ j ∈ range n, dilatedSign i (j+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_Ioc_succ_top (Nat.zero_le n), sum_range_succ, ih]
  have he := alt_at_multiple (fun _ => (1:ℝ)) n i (mem_Ioc.mp hi).1
  simp only [mul_one, alt, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero] at he
  rw [hp, he, sub_eq_iff_eq_add]
  exact_mod_cast (Nat.mod_add_div (n/i) 2).symm

/-- Sum the depth coefficients over the denominators with quotient q. -/
theorem depthWeight_interval (r t q : ℕ) (hq : 1 ≤ q) :
    (∑ d ∈ Ioc (t/(q+1)) (t/q), depthWeight r d) =
      ∑ i ∈ Ioc 0 r, removalWeight i * parityGap (q*i) ((q+1)*i) t := by
  have h : (∑ d ∈ Ioc (t/(q+1)) (t/q), depthWeight r d) =
      (∑ d ∈ Ioc 0 (t/q), depthWeight r d) - ∑ d ∈ Ioc 0 (t/(q+1)), depthWeight r d := by
    rw [← sum_Ioc_consecutive _ (Nat.zero_le (t/(q+1)))
      (Nat.div_le_div_left (Nat.le_succ q) hq), add_sub_cancel_left]
  rw [h, depthWeight_prefix, depthWeight_prefix, ← sum_sub_distrib]
  simp only [parityGap, Nat.div_div_eq_div_mul, mul_sub]

/-- Beyond the first band the shifted row coefficient is a sum of parity differences. -/
theorem shiftWeight_wave (m a r t : ℕ) (ha : 1 ≤ a) (hr : 1 ≤ r)
    (hl : 2*a ≤ t) (hu : t ≤ m^2) :
    shiftWeight m a r t = oldWave m a r t := by
  unfold shiftWeight oldWave
  apply congrArg Neg.neg
  calc
    _ = ∑ d ∈ Ioc 0 (m^2), depthWeight r d *
        (if t/d ∈ Ico a (2*a) then bandWeight m (t/d) else 0) := by
      refine sum_subset (Ioc_subset_Ioc_left (Nat.zero_le r)) ?_
      intro d hd hn
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hd
      have hdr : d ≤ r := le_of_not_gt (fun h => hn (mem_Ioc.mpr ⟨h,hhi⟩))
      by_cases he : d = 1
      · subst d
        rw [Nat.div_one, ite_eq_right (fun h => hl.not_gt (mem_Ico.mp h).2), mul_zero]
      · obtain ⟨_,_,h⟩ := depthWeight_bound
        rw [(h r hr).2.1 d (by omega) hdr, zero_mul]
    _ = ∑ d ∈ Ioc 0 (m^2), ∑ q ∈ Ico a (2*a),
        if t/d = q then bandWeight m q * depthWeight r d else 0 := by
      refine sum_congr rfl fun d _ => ?_
      simp [mul_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      have hq' := ha.trans (mem_Ico.mp hq).1
      have hset : (Ioc 0 (m^2)).filter (fun d => t/d = q) = Ioc (t/(q+1)) (t/q) := by
        ext d
        simp only [mem_filter, mem_Ioc]
        by_cases hd : 0 < d
        · have hlo : q ≤ t/d ↔ d ≤ t/q := by
            rw [Nat.le_div_iff_mul_le hd, Nat.le_div_iff_mul_le hq', Nat.mul_comm]
          have hhi : t/d < q+1 ↔ t/(q+1) < d := by
            rw [Nat.div_lt_iff_lt_mul hd, Nat.div_lt_iff_lt_mul (Nat.succ_pos q), Nat.mul_comm]
          have := (Nat.div_le_self t q).trans hu
          omega
        · simp [show d = 0 by omega]
      rw [← sum_filter, hset, ← mul_sum, depthWeight_interval r t q hq']

end PrimeGeometry.Layers
