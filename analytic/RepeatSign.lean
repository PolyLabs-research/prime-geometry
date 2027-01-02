module

public import RepeatOdd
public import RepeatGroup

/-!
# Signed contribution to one endpoint from a fixed band location

The quotient is odd exactly in the highest valuation class. Every
other class has the opposite sign. Within any one class the sign
factors out of the complete sum of removal weights.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem repeat_quotient_sign (b u : ℕ) (hb : 1 ≤ b) (h : u ∣ b) :
    (-1:ℝ)^(b/u+1) = if padicValNat 2 u = padicValNat 2 b then 1 else -1 := by
  have hpos : b/u ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hb h) (Nat.pos_of_dvd_of_pos h hb)).ne'
  have hle : padicValNat 2 u ≤ padicValNat 2 b :=
    (padicValNat_dvd_iff_le (by omega : b ≠ 0)).mp (pow_padicValNat_dvd.trans h)
  have he : 2 ∣ b/u ↔ padicValNat 2 u ≠ padicValNat 2 b := by
    rw [dvd_iff_padicValNat_ne_zero hpos, padicValNat.div_of_dvd h]
    omega
  split_ifs with hv
  · have hodd := mt he.mp (not_not.mpr hv)
    exact (Nat.even_iff.mpr (by omega : (b/u+1) % 2 = 0)).neg_one_pow
  · have heven := he.mpr hv
    exact (Nat.odd_iff.mpr (by omega : (b/u+1) % 2 = 1)).neg_one_pow

/-- A band location p contributes only at its power-of-two multiples.
The last class is positive, and all earlier classes are negative. -/
theorem repeat_lift (A p b k t w : ℕ) (hp : 1 ≤ p) (hb : 1 ≤ b) (hle : b ≤ A)
    (hpb : p ∣ b) (hnt : b / p = 2^t * w) (hw : Odd w) :
    (∑ i ∈ Ioc 0 A, removalWeight i * repeatSign k b (p*i)) =
      if w = 1 ∧ padicValNat 2 p ≤ k ∧ k ≤ padicValNat 2 p + t then
        (if k = padicValNat 2 p + t then 1 else -1) * (2:ℝ)^(k - padicValNat 2 p - 1)
      else 0 := by
  have hp' : p ≠ 0 := by omega
  have hcut : 2^t*w ≤ A := hnt.ge.trans ((Nat.div_le_self b p).trans hle)
  have hdiv (i : ℕ) : p*i ∣ b ↔ i ∣ 2^t*w := by
    rw [← hnt, Nat.dvd_div_iff_mul_dvd hpb]
  have hshort : (∑ i ∈ Ioc 0 A, removalWeight i * repeatSign k b (p*i)) =
      ∑ i ∈ Ioc 0 (2^t*w), removalWeight i * repeatSign k b (p*i) := by
    symm
    refine sum_subset (Ioc_subset_Ioc_right hcut) ?_
    intro i hi hi'
    have hd : ¬ p*i ∣ b := by
      intro hd
      exact hi' (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,
        Nat.le_of_dvd (Nat.mul_pos (by positivity) hw.pos) ((hdiv i).mp hd)⟩)
    simp [repeatSign,hd]
  rw [hshort]
  by_cases hk : padicValNat 2 p ≤ k
  · have hval : padicValNat 2 b = padicValNat 2 p + t := by
      conv_lhs => rw [← Nat.mul_div_cancel' hpb, hnt]
      rw [padicValNat.mul hp' (mul_ne_zero (by positivity) hw.pos.ne'),
        padicValNat.mul (by positivity) hw.pos.ne', padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hw.coprime_two_left),
        Nat.add_zero]
    let s : ℝ := if k = padicValNat 2 p + t then 1 else -1
    calc
      _ = s * ∑ i ∈ Ioc 0 (2^t*w), removalWeight i *
          (if i ∣ 2^t*w ∧ padicValNat 2 i = k - padicValNat 2 p then (1:ℝ) else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have hi' := (mem_Ioc.mp hi).1.ne'
        have h : (p*i ∣ b ∧ padicValNat 2 (p*i) = k) ↔
            (i ∣ 2^t*w ∧ padicValNat 2 i = k - padicValNat 2 p) := by
          rw [hdiv i, padicValNat.mul hp' hi']
          omega
        by_cases hd : p*i ∣ b ∧ padicValNat 2 (p*i) = k
        · rw [repeatSign, ite_eq_left hd, ite_eq_left (h.mp hd),
            repeat_quotient_sign _ _ hb hd.1, hd.2, hval, mul_one, mul_comm]
        · rw [repeatSign, ite_eq_right hd, ite_eq_right (mt h.mpr hd), mul_zero, mul_zero]
      _ = _ := by
        rw [repeat_odd_sum t w _ hw]
        have he : (k - padicValNat 2 p ≤ t ∧ w = 1) ↔
            w = 1 ∧ padicValNat 2 p ≤ k ∧ k ≤ padicValNat 2 p + t := by omega
        rw [if_congr he rfl rfl, mul_ite, mul_zero]
  · rw [ite_eq_right (fun h => hk h.2.1)]
    refine sum_eq_zero fun i hi => ?_
    have hi' := (mem_Ioc.mp hi).1.ne'
    have hne : padicValNat 2 (p*i) ≠ k := by rw [padicValNat.mul hp' hi']; omega
    simp [repeatSign,hne]

end PrimeGeometry.Layers
