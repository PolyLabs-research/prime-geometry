module

public import RepeatSign
public import RepeatFront

/-!
# Only repeated doublings of band endpoints survive

The extension through the first surviving row permits the full
divisor sum. Evaluate each side of every band independently.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- The contribution of p to class k at b, before the band weight.
It vanishes unless b is obtained by doubling p zero or more times. -/
noncomputable def repeatDyadic (p b k : ℕ) : ℝ :=
  let t := padicValNat 2 (b/p)
  let h := padicValNat 2 p
  if b = p * 2^t ∧ h ≤ k ∧ k ≤ h + t then
    (if k = h+t then 1 else -1) * (2:ℝ)^(k-h-1)
  else 0

theorem repeat_dyadic (A p b k : ℕ) (hp : 1 ≤ p) (hb : 1 ≤ b) (hle : b ≤ A) :
    (∑ i ∈ Ioc 0 A, removalWeight i * repeatSign k b (p*i)) =
      repeatDyadic p b k := by
  by_cases hpb : p ∣ b
  · have hn : b / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hb hpb) hp).ne'
    obtain ⟨t,w,hw,h⟩ := Nat.exists_eq_two_pow_mul_odd hn
    have hv : padicValNat 2 (b/p) = t := by
      rw [h, padicValNat.mul (by positivity) hw.pos.ne', padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hw.coprime_two_left),
        add_zero]
    have hiff : b = p * 2^t ↔ w = 1 := by
      constructor
      · intro he
        have hx := h
        rw [he, Nat.mul_div_cancel_left _ hp] at hx
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^t) (hx.symm.trans (mul_one _).symm)
      · intro he
        rw [he,mul_one] at h
        exact (Nat.mul_div_cancel' hpb).symm.trans (congrArg (p * ·) h)
    rw [repeat_lift A p b k t w hp hb hle hpb h hw]
    simp only [repeatDyadic,hv,hiff]
  · have hn (t : ℕ) : b ≠ p * 2^t := fun h => hpb ⟨_,h⟩
    have hz (i : ℕ) : ¬ p*i ∣ b := fun h => hpb ((dvd_mul_right _ _).trans h)
    simp [repeatDyadic,repeatSign,hn,hz]

/-- Exact class coefficients on the interior. The two appearances of an
internal p have opposite band weights. -/
theorem repeat_band (m a r d e k b : ℕ) (ha : a = 15 * overlapLevel m)
    (hde : FrontPair r d e) (hg : e ≤ 2*r) (hgap : a*e ≤ (a+1)*d)
    (hb : 1 ≤ b) (hlt : b < a*e) :
    repeatWeight (2*a*r) (mergedWidth m a r d e) k b =
      -(2 * ∑ q ∈ Ico a (2*a), bandWeight m q *
        (repeatDyadic q b k - repeatDyadic (q+1) b k)) := by
  have ha' : 1 ≤ a := by unfold overlapLevel at ha; omega
  have hd := hde.1
  have he := hde.2.1
  have hz (x : ℕ) (hx : a*e ≤ x) : repeatSign k b x = 0 := by
    have hn : ¬ x ∣ b := fun h => (not_lt.mpr (Nat.le_of_dvd hb h)) (hlt.trans_le hx)
    simp [repeatSign,hn]
  rw [repeatWeight, ← widthForm_merged m a r d e ha' (by omega) (by omega) he hg,
    repeat_front m a r d e _ ha hde hg hgap hz, mul_neg]
  congr 2
  apply sum_congr rfl
  intro q hq
  have hq' := ha'.trans (mem_Ico.mp hq).1
  rw [repeat_dyadic _ _ _ _ hq' hb hlt.le, repeat_dyadic _ _ _ _ (Nat.succ_pos q) hb hlt.le]

/-- In particular, an interior denominator outside the doubling sequences
contributes exactly zero in every class. -/
theorem repeat_vanish (m a r d e k b : ℕ) (ha : a = 15 * overlapLevel m)
    (hde : FrontPair r d e) (hg : e ≤ 2*r) (hgap : a*e ≤ (a+1)*d)
    (hb : 1 ≤ b) (hlt : b < a*e)
    (h : ∀ p : ℕ, a ≤ p → p ≤ 2*a → ∀ t : ℕ, b ≠ p * 2^t) :
    repeatWeight (2*a*r) (mergedWidth m a r d e) k b = 0 := by
  rw [repeat_band _ _ _ _ _ _ _ ha hde hg hgap hb hlt, sum_eq_zero, mul_zero, neg_zero]
  intro q hq
  obtain ⟨hl,hu⟩ := mem_Ico.mp hq
  simp [repeatDyadic, h q hl hu.le, h (q+1) (by omega) hu]

end PrimeGeometry.Layers
