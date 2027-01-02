module

public import RowStrip

/-!
# Which doubled contributions survive?

In the strip from 2(D+1) through 3(D+1)-1 only k and possibly k/2
are missing from the divisor sum. A doubled odd integer loses both
terms, and their Möbius values add to zero.
-/

public section

namespace PrimeGeometry.Layers

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The only proper divisor above the cutoff in this strip is k/2,
and that occurs precisely for even k. -/
theorem shared_second_coeff (D k : ℕ) (_hd : 1 ≤ D)
    (hl : 2*(D+1) ≤ k) (hu : k < 3*(D+1)) :
    directCoeff D k = -(μ k:ℝ) - (if 2 ∣ k then (μ (k/2):ℝ) else 0) := by
  have hz : (∑ d ∈ k.divisors, (μ d : ℝ)) = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f k)
      (coe_moebius_mul_coe_zeta (R := ℝ))
    simpa only [coe_mul_zeta_apply,intCoe_apply,one_apply,ite_eq_right (show k ≠ 1 by omega)] using h
  have hs : k.divisors.filter (fun d => d ≤ D) =
      k.properDivisors.filter (fun d => d ≤ D) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.mem_properDivisors]
    exact ⟨fun h => ⟨⟨h.1.1,by omega⟩,h.2⟩,fun h => ⟨⟨h.1.1,by omega⟩,h.2⟩⟩
  have he : k.properDivisors.filter (fun d => ¬ d ≤ D) =
      if 2 ∣ k then {k/2} else ∅ := by
    ext d
    rw [mem_filter]
    constructor
    · rintro ⟨h,h'⟩
      have hr := Nat.one_lt_div_of_mem_properDivisors h
      have hp := Nat.pos_of_mem_properDivisors h
      have hv := (Nat.mem_properDivisors.mp h).1
      have hr' : k/d < 3 := by
        rw [Nat.div_lt_iff_lt_mul hp]
        omega
      have hh := Nat.div_mul_cancel hv
      rw [show k/d = 2 by omega] at hh
      rw [ite_eq_left (show 2 ∣ k from ⟨d,hh.symm⟩),mem_singleton]
      omega
    · split
      · intro h
        rw [mem_singleton] at h
        rw [Nat.mem_properDivisors]
        exact ⟨⟨⟨2,by omega⟩,by omega⟩,by omega⟩
      · simp
  rw [← Nat.insert_self_properDivisors (show k ≠ 0 by omega),sum_insert Nat.self_notMem_properDivisors,
    ← sum_filter_add_sum_filter_not k.properDivisors (fun d => d ≤ D), he] at hz
  rw [directCoeff,hs]
  split_ifs at hz ⊢ <;> simp only [sum_singleton,sum_empty] at hz <;> linarith

/-- In the second strip every integer congruent to 2 modulo 4 has
zero coefficient, independent of whether its odd part is squarefree. -/
theorem shared_odd_double (D r : ℕ) (hd : 1 ≤ D) (hr : D < r) (ho : Odd r)
    (hu : 2*r < 3*(D+1)) : directCoeff D (2*r) = 0 := by
  rw [shared_second_coeff D (2*r) hd (by omega) hu, ite_eq_left (dvd_mul_right 2 r),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    isMultiplicative_moebius.2 ho.coprime_two_left, moebius_apply_prime Nat.prime_two]
  push_cast
  ring

theorem shared_second_support (D k : ℕ) (hd : 1 ≤ D)
    (hl : 2*(D+1) ≤ k) (hu : k < 3*(D+1)) (hne : directCoeff D k ≠ 0) :
    Odd k ∨ 4 ∣ k := by
  by_contra h
  change ¬ (Odd k ∨ 4 ∣ k) at h
  rw [Nat.odd_iff] at h
  have hr : Odd (k/2) := by rw [Nat.odd_iff]; omega
  exact hne (by simpa only [show 2*(k/2) = k by omega] using
    shared_odd_double D (k/2) hd (by omega) hr (by omega))

/-- Pair d and pd for divisors of the p-free part r. A pair can
contribute only if d fits below the cutoff and pd exceeds it. -/
theorem shared_prime_step (D p r : ℕ) (hp : p.Prime) (hr : p.Coprime r) :
    directCoeff D (p*r) = directCoeff D r - directCoeff (D/p) r := by
  have hp' := hp.pos
  have hn : r ≠ 0 := by
    rintro rfl
    exact hp.ne_one (by simpa using hr)
  let s := (p*r).divisors.filter (fun d => d ≤ D)
  have hsmall : s.filter (fun d => ¬ p ∣ d) = r.divisors.filter (fun d => d ≤ D) := by
    ext d
    simp only [s,mem_filter,Nat.mem_divisors]
    constructor
    · exact fun h => ⟨⟨(hp.coprime_iff_not_dvd.mpr h.2).symm.dvd_of_dvd_mul_left h.1.1.1,
        hn⟩,h.1.2⟩
    · exact fun h => ⟨⟨⟨dvd_mul_of_dvd_right h.1.1 _,by positivity⟩,h.2⟩,
        fun h' => hp.coprime_iff_not_dvd.mp hr (h'.trans h.1.1)⟩
  have hlarge : s.filter (fun d => p ∣ d) =
      (r.divisors.filter (fun d => d ≤ D/p)).image (fun d => p*d) := by
    ext d
    simp only [s,mem_filter,Nat.mem_divisors,mem_image]
    constructor
    · rintro ⟨⟨⟨h₁,_⟩,h₂⟩,q,rfl⟩
      rw [Nat.mul_comm p q] at h₂
      exact ⟨q,⟨⟨(Nat.mul_dvd_mul_iff_left hp').mp h₁,hn⟩,
        (Nat.le_div_iff_mul_le hp').mpr h₂⟩,rfl⟩
    · rintro ⟨q,⟨⟨h₁,_⟩,h₂⟩,rfl⟩
      have hu := (Nat.le_div_iff_mul_le hp').mp h₂
      rw [Nat.mul_comm q p] at hu
      exact ⟨⟨⟨Nat.mul_dvd_mul_left p h₁,by positivity⟩,hu⟩,dvd_mul_right _ _⟩
  have he : ∑ d ∈ s with p ∣ d, (μ d:ℝ) = -directCoeff (D/p) r := by
    rw [hlarge,sum_image (by
      exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp' h),directCoeff,← sum_neg_distrib]
    refine sum_congr rfl fun d h => ?_
    have hc := hr.of_dvd_right (Nat.dvd_of_mem_divisors (mem_filter.mp h).1)
    rw [isMultiplicative_moebius.2 hc,moebius_apply_prime hp]
    simp
  change ∑ d ∈ s, (μ d:ℝ) = directCoeff D r - directCoeff (D/p) r
  rw [← sum_filter_add_sum_filter_not s (fun d => p ∣ d),he,hsmall,add_comm,← sub_eq_add_neg]
  rfl

/-- Higher powers of an already present prime give no further
change, because no squareful divisor has nonzero Möbius value. -/
theorem shared_prime_power (D p r a : ℕ) (hp : p.Prime) (hr : p.Coprime r) (ha : 1 ≤ a) :
    directCoeff D (p^a*r) = directCoeff D r - directCoeff (D/p) r := by
  have hp' := hp.pos
  have hn : r ≠ 0 := by
    rintro rfl
    exact hp.ne_one (by simpa using hr)
  rw [← shared_prime_step D p r hp hr, directCoeff,directCoeff]
  symm
  refine sum_subset ?_ ?_
  · intro d h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have he : p*r ∣ p^a*r := Nat.mul_dvd_mul (dvd_pow_self _ (by omega)) (dvd_refl _)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors h₁).trans he,by positivity⟩,h₂⟩
  · intro d h hs
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have hsq : ¬ Squarefree d := by
      intro hf
      have he : p^a*r ∣ (p*r)^a := by
        rw [mul_pow]
        exact Nat.mul_dvd_mul_left _ (dvd_pow_self _ (by omega))
      have hd := (hf.dvd_pow_iff_dvd (show a ≠ 0 by omega)).mp
        ((Nat.dvd_of_mem_divisors h₁).trans he)
      exact hs (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,by positivity⟩,h₂⟩)
    simp [moebius_eq_zero_of_not_squarefree hsq]

/-- All strips have the same one-band formula along each p-power chain. -/
theorem shared_prime_band (D p r a : ℕ) (hp : p.Prime) (hr : p.Coprime r) (ha : 1 ≤ a) :
    directCoeff D (p^a*r) =
      ∑ d ∈ r.divisors.filter (fun d => D/p < d ∧ d ≤ D), (μ d:ℝ) := by
  let s := r.divisors.filter (fun d => d ≤ D)
  have h₁ : s.filter (fun d => d ≤ D/p) = r.divisors.filter (fun d => d ≤ D/p) := by
    ext d
    simp only [s,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (Nat.div_le_self _ _)⟩,h.2⟩⟩
  have h₂ : s.filter (fun d => ¬ d ≤ D/p) =
      r.divisors.filter (fun d => D/p < d ∧ d ≤ D) := by
    ext d
    simp only [s,mem_filter,not_le]
    tauto
  rw [shared_prime_power D p r a hp hr ha]
  change (∑ d ∈ s, (μ d:ℝ)) - directCoeff (D/p) r = _
  rw [← sum_filter_add_sum_filter_not s (fun d => d ≤ D/p),h₁,h₂, directCoeff,
    add_sub_cancel_left]

/-- In the second strip the actual nonzero coefficients are odd
squarefree indices and four times odd squarefree indices.
The two families come with opposite signs on their odd cores. -/
theorem shared_second_families (D k : ℕ) (hd : 1 ≤ D)
    (hl : 2*(D+1) ≤ k) (hu : k < 3*(D+1)) :
    directCoeff D k = (if Odd k then -(μ k:ℝ) else 0) +
      (if 4 ∣ k ∧ Odd (k/4) then (μ (k/4):ℝ) else 0) := by
  by_cases ho : Odd k
  · have he : ¬ 2 ∣ k := Nat.prime_two.coprime_iff_not_dvd.mp ho.coprime_two_left
    have hf : ¬ 4 ∣ k := by omega
    simp [shared_second_coeff D k hd hl hu,ho,he,hf]
  rw [ite_eq_right ho,zero_add]
  rw [Nat.odd_iff] at ho
  by_cases hf : 4 ∣ k
  · have hk : μ k = 0 := moebius_eq_zero_of_not_squarefree (by
      intro hs
      exact Nat.prime_two.not_isUnit (hs 2 (show 2 * 2 ∣ k from hf)))
    rw [shared_second_coeff D k hd hl hu, hk,Int.cast_zero,neg_zero,zero_sub,
      ite_eq_left (show 2 ∣ k by omega)]
    by_cases ho' : Odd (k/4)
    · rw [ite_eq_left ⟨hf,ho'⟩]
      have hm := isMultiplicative_moebius.2 ho'.coprime_two_left
      rw [moebius_apply_prime Nat.prime_two,show 2 * (k/4) = k/2 by omega] at hm
      simp [hm]
    · rw [ite_eq_right (fun h => ho' h.2)]
      rw [Nat.odd_iff] at ho'
      have hk' : μ (k/2) = 0 := moebius_eq_zero_of_not_squarefree (by
        intro hs
        exact Nat.prime_two.not_isUnit (hs 2 (show 2 * 2 ∣ k/2 by omega)))
      simp [hk']
  · rw [ite_eq_right (fun h => hf h.1)]
    by_contra h
    have hh := shared_second_support D k hd hl hu h
    rw [Nat.odd_iff] at hh
    tauto

theorem shared_second_nonzero (D k : ℕ) (hd : 1 ≤ D)
    (hl : 2*(D+1) ≤ k) (hu : k < 3*(D+1)) :
    directCoeff D k ≠ 0 ↔
      (Odd k ∧ Squarefree k) ∨ (4 ∣ k ∧ Odd (k/4) ∧ Squarefree (k/4)) := by
  rw [shared_second_families D k hd hl hu]
  by_cases ho : Odd k
  · have hn : ¬ 4 ∣ k := by rw [Nat.odd_iff] at ho; omega
    simp [ho,hn,← moebius_ne_zero_iff_squarefree]
  · by_cases h : 4 ∣ k ∧ Odd (k/4)
    · simp [ho,h.1,h.2,← moebius_ne_zero_iff_squarefree]
    · simp [ho,h,← and_assoc]

/-- A p-free core just above D with no divisor from 2 through p
gives zero along its entire positive p-power chain. -/
theorem shared_prime_vanish (D p r a : ℕ) (hp : p.Prime) (ha : 1 ≤ a)
    (hr : D < r) (hu : p*r < (p+1)*(D+1)) (hf : ∀ q : ℕ, q ∣ r → 2 ≤ q → p < q) :
    directCoeff D (p^a*r) = 0 := by
  have hc := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ r from
    fun h => (lt_irrefl p) (hf _ h hp.two_le))
  rw [shared_prime_band D p r a hp hc ha]
  refine sum_eq_zero fun d h => ?_
  obtain ⟨hv,hl,hd⟩ := mem_filter.mp h
  have he := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hv)
  have hq : 2 ≤ r/d := Nat.one_lt_div_of_mem_properDivisors
    (Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors hv,hd.trans_lt hr⟩)
  have hk : p+1 ≤ r/d := hf _ (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hv)) hq
  have hm : D+1 ≤ p*d := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp.pos).mp hl
  have hb := Nat.mul_le_mul hk hm
  rw [show r/d*(p*d) = p*r from by rw [← mul_assoc,mul_comm (r/d),mul_assoc,he]] at hb
  exact (hu.not_ge hb).elim

/-- No later doubling can undo the cancellation at an odd core
in the first half of the initial strip. -/
theorem shared_odd_chain (D r a : ℕ) (ha : 1 ≤ a) (hr : D < r) (ho : Odd r)
    (hu : 2*r < 3*(D+1)) : directCoeff D (2^a*r) = 0 := by
  refine shared_prime_vanish D 2 r a Nat.prime_two ha hr hu ?_
  intro q hq h
  have ht := Nat.prime_two.coprime_iff_not_dvd.mp ho.coprime_two_left
  by_contra hh
  rw [show q = 2 by omega] at hq
  exact ht hq

end PrimeGeometry.Layers
