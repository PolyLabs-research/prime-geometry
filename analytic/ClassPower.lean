module

public import CommonCentre

/-!
# A lone power of two in the endpoint expansion

A width which is a power of two has only powers of two as divisors.
If one divisor q is strictly between a and 2a, it is the unique
divisor in the closed interval. Only the terms at q−1 and q can
therefore contribute to that width from the old bands.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem power_gap (q p k : ℕ) (hq : q ∣ 2^k) (hp : p ∣ 2^k)
    (hlt : q < p) : 2*q ≤ p := by
  obtain ⟨u,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hq
  obtain ⟨v,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hp
  have huv : u < v := by
    by_contra! hn
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hn).not_gt hlt
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) huv

private theorem power_match (a q i p j k : ℕ) (hq : a < q) (hq' : q < 2*a)
    (hp : a ≤ p) (hp' : p ≤ 2*a) (hw : q*i = 2^k)
    (h : p*j = q*i) : p = q ∧ j = i := by
  have hdq : q ∣ 2^k := ⟨i,hw.symm⟩
  have hdp : p ∣ 2^k := ⟨j,(h.trans hw).symm⟩
  have he : p = q := by
    rcases lt_trichotomy p q with hlt|he|hlt
    · have := power_gap p q k hdp hdq hlt
      omega
    · exact he
    · have := power_gap q p k hdq hdp hlt
      omega
  rw [he] at h
  exact ⟨he, Nat.eq_of_mul_eq_mul_left (by omega) h⟩

/-- Both adjacent endpoints contribute at q, and all other old and
new coefficients vanish at the specified width. -/
theorem mergedWidth_power (m a r d e q i k : ℕ)
    (hq : a < q) (hq' : q < 2*a) (hi : 1 ≤ i) (hi' : i ≤ r)
    (hw : q*i = 2^k) (hne : q*i ≠ a*e) (hnd : q*i ≠ a*d) :
    mergedWidth m a r d e (q*i) =
      (bandWeight m (q-1) - bandWeight m q) * removalWeight i := by
  let f := fun p => ∑ j ∈ Ioc 0 r, removalWeight j * (if p*j = q*i then (1:ℝ) else 0)
  have hf : f q = removalWeight i := by
    unfold f
    rw [sum_eq_single_of_mem i (mem_Ioc.mpr ⟨hi,hi'⟩)]
    · simp
    · intro j _ hji
      rw [ite_eq_right (fun h => hji (Nat.eq_of_mul_eq_mul_left (by omega) h)), mul_zero]
  have hz (p : ℕ) (hp : a ≤ p) (hp' : p ≤ 2*a) (h : p ≠ q) : f p = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (fun he => h (power_match a q i p j k hq hq' hp hp' hw he).1), mul_zero]
  have h₁ : (∑ p ∈ Ico a (2*a), bandWeight m p * f p) = bandWeight m q * removalWeight i := by
    rw [sum_eq_single_of_mem q (mem_Ico.mpr ⟨hq.le,hq'⟩),hf]
    intro p hp hne'
    obtain ⟨hp,hp'⟩ := mem_Ico.mp hp
    rw [hz p hp hp'.le hne',mul_zero]
  have h₂ : (∑ p ∈ Ico a (2*a), bandWeight m p * f (p+1)) =
      bandWeight m (q-1) * removalWeight i := by
    rw [sum_eq_single_of_mem (q-1) (mem_Ico.mpr ⟨by omega,by omega⟩),
      Nat.sub_add_cancel (by omega : 1 ≤ q),hf]
    intro p hp hne'
    obtain ⟨hp,hp'⟩ := mem_Ico.mp hp
    rw [hz (p+1) (by omega) hp' (by omega),mul_zero]
  unfold mergedWidth widthForm
  simp only [ite_eq_right (Ne.symm hne), ite_eq_right (Ne.symm hnd), sub_self, mul_zero, add_zero,
    mul_sub, sum_sub_distrib]
  unfold f at h₁ h₂
  rw [h₁,h₂]
  ring

private theorem removalWeight_power (n k : ℕ) (hn : 2 ≤ n) (he : n ∣ 2^k) :
    removalWeight n = (n:ℝ)/2 := by
  obtain ⟨z,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp he
  cases z with
  | zero => simp at hn
  | succ z =>
    have h := removalWeight_odd_part 1 (z+1) odd_one
    simp only [mul_one, Nat.add_sub_cancel] at h
    rw [h]
    simp [pow_succ]

/-- The only change across a power of two in this window is the jump
at 4h. The endpoints at multiples of 3 and 5 cannot intervene. -/
theorem bandWeight_power (m q h k : ℕ) (hq : q = 4*h) (hw : q ∣ 2^k)
    (hl : overlapCut m < h) (hu : h ≤ 2*overlapCut m) :
    bandWeight m (q-1) - bandWeight m q = 3 * removalWeight h := by
  have h3 : ¬ 3 ∣ q := fun hd =>
    (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (hd.trans hw))
  have h5 : ¬ 5 ∣ q := fun hd =>
    (by decide : ¬ 5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow (hd.trans hw))
  unfold bandWeight rowWeight
  rw [show (q-1)/5 = q/5 by omega, show (q-1)/3 = q/3 by omega,
    ← sum_sub_distrib, sum_eq_single_of_mem h (mem_Ioc.mpr ⟨by omega,by omega⟩)]
  · rw [ite_eq_right (by omega : ¬4*h ≤ q-1), ite_eq_left hq.ge,
      depthWeight_window _ _ hl hu]
    ring
  · intro j _ hj
    have heq : (4*j ≤ q-1) ↔ (4*j ≤ q) := by omega
    simp [heq]

/-- In the first depth window the surviving coefficient is exactly
three sixteenths of the width if the row index is at least two. -/
theorem mergedWidth_power_value (m a r d e q i k h : ℕ)
    (hq : a < q) (hq' : q < 2*a) (hi : 2 ≤ i) (hi' : i ≤ r)
    (hw : q*i = 2^k) (hne : q*i ≠ a*e) (hnd : q*i ≠ a*d)
    (hh : q = 4*h) (hl : overlapCut m < h) (hu : h ≤ 2*overlapCut m) :
    mergedWidth m a r d e (q*i) = 3*(q:ℝ)*i/16 := by
  have hdq : q ∣ 2^k := ⟨i,hw.symm⟩
  have hdi : i ∣ 2^k := ⟨q,hw.symm.trans (mul_comm q i)⟩
  have hdh : h ∣ 2^k := dvd_trans (show h ∣ q by rw [hh]; exact dvd_mul_left _ _) hdq
  have hh2 : 2 ≤ h := by
    unfold overlapCut overlapLevel at hl
    omega
  rw [mergedWidth_power m a r d e q i k hq hq' (by omega) hi' hw hne hnd,
    bandWeight_power m q h k hh hdq hl hu,
    removalWeight_power h k hh2 hdh, removalWeight_power i k hi hdi, hh]
  push_cast
  ring

/-- For the actual lower endpoint 15L it suffices to have a divisor
in [20L,30L). Neither new endpoint can coincide with a power of two,
since both are multiples of three. -/
theorem mergedWidth_power_band (m r d e q i k : ℕ)
    (hq : 20*overlapLevel m ≤ q) (hq' : q < 30*overlapLevel m)
    (hi : 2 ≤ i) (hi' : i ≤ r) (hw : q*i = 2^k) :
    mergedWidth m (15*overlapLevel m) r d e (q*i) = 3*(q:ℝ)*i/16 := by
  have hL : 1 ≤ overlapLevel m := by unfold overlapLevel; omega
  have hdq : q ∣ 2^k := ⟨i,hw.symm⟩
  have h4 : 4 ∣ q := by
    obtain ⟨n,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdq
    have hn : 2 ≤ n := by
      by_contra! hn
      have : 2^n ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact pow_dvd_pow 2 hn
  obtain ⟨h,hh⟩ := h4
  have hne (j : ℕ) : q*i ≠ 15*overlapLevel m*j := by
    intro he
    have h3 : 3 ∣ 2^k := by
      rw [← hw,he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3)
  exact mergedWidth_power_value m _ r d e q i k h (by omega) (by omega)
    hi hi' hw (hne e) (hne d) hh (by unfold overlapCut; omega) (by unfold overlapCut; omega)

end PrimeGeometry.Layers
