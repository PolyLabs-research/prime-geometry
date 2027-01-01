module

public import ShiftBarrier

/-!
# The first two surviving dilations

Every squarefree index in (r, 2r] has nonzero depth weight. Two such
indices therefore give upper bounds for the first two surviving indices,
even when an earlier survivor is not squarefree.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The first and second nonzero depth weights strictly after r. -/
def FrontPair (r d e : ℕ) : Prop :=
  r < d ∧ d < e ∧ depthWeight r d ≠ 0 ∧ depthWeight r e ≠ 0 ∧
    (∀ i : ℕ, r < i → i < d → depthWeight r i = 0) ∧
    (∀ i : ℕ, d < i → i < e → depthWeight r i = 0)

/-- On squarefree indices the removal weight is the Möbius value of
the odd part. The even case uses μ(2k) = −μ(k) and adds back 2μ(k). -/
private theorem removalWeight_squarefree {n : ℕ} (hs : Squarefree n) :
    removalWeight n ≠ 0 := by
  have hn := Nat.pos_of_ne_zero hs.ne_zero
  rw [removalWeight_moebius n hn]
  by_cases he : 2 ∣ n
  · rw [ite_eq_left he]
    obtain ⟨k, rfl⟩ := he
    obtain ⟨hc, _, hk⟩ := Nat.squarefree_mul_iff.mp hs
    rw [isMultiplicative_moebius.2 hc, moebius_apply_prime Nat.prime_two,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), removalWeight_moebius k (by omega),
      ite_eq_right (Nat.prime_two.coprime_iff_not_dvd.mp hc)]
    push_cast
    convert (show (μ k : ℝ) ≠ 0 by exact_mod_cast moebius_ne_zero_iff_squarefree.mpr hk) using 1
    ring
  · rw [ite_eq_right he, mul_zero, add_zero]
    exact_mod_cast moebius_ne_zero_iff_squarefree.mpr hs

private theorem next_nonzero (r a b : ℕ) (hab : a < b) (hb : depthWeight r b ≠ 0) :
    ∃ d : ℕ, a < d ∧ d ≤ b ∧ depthWeight r d ≠ 0 ∧
      ∀ i : ℕ, a < i → i < d → depthWeight r i = 0 := by
  classical
  have hex : ∃ d : ℕ, a < d ∧ depthWeight r d ≠ 0 := ⟨b, hab, hb⟩
  obtain ⟨hl, hn⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hl, Nat.find_min' hex ⟨hab, hb⟩, hn, ?_⟩
  intro i hi hi'
  by_contra h
  exact Nat.find_min hex hi' ⟨hi, h⟩

/-- Two squarefree witnesses put both survivors inside the same window. -/
theorem frontPair_of_squarefree (r h : ℕ) (hr : h ≤ r)
    (hs : ∃ d e : ℕ, r < d ∧ d < e ∧ e ≤ r+h ∧ Squarefree d ∧ Squarefree e) :
    ∃ d e : ℕ, FrontPair r d e ∧ e ≤ r+h := by
  obtain ⟨u, v, hu, huv, hv, hsu, hsv⟩ := hs
  have nonzero (i : ℕ) (hl : r < i) (hh : i ≤ r+h) (hi : Squarefree i) :
      depthWeight r i ≠ 0 := by
    rw [depthWeight_window r i hl (by omega), neg_ne_zero]
    exact removalWeight_squarefree hi
  obtain ⟨d, hd, hdu, hnd, hzd⟩ :=
    next_nonzero r r u hu (nonzero u hu (by omega) hsu)
  obtain ⟨e, he, hev, hne, hze⟩ :=
    next_nonzero r d v (hdu.trans_lt huv) (nonzero v (hu.trans huv) hv hsv)
  exact ⟨d, e, ⟨hd, he, hnd, hne, hzd, hze⟩, hev.trans hv⟩

/-- The two indices depend only on the removal depth. -/
theorem frontPair_unique {r d e u v : ℕ} (hp : FrontPair r d e) (hq : FrontPair r u v) :
    d = u ∧ e = v := by
  obtain ⟨hd, he, hnd, hne, hzd, hze⟩ := hp
  obtain ⟨hu, hv, hnu, hnv, hzu, hzv⟩ := hq
  have h : d = u := le_antisymm
    (le_of_not_gt fun h => hnu (hzd u hu h))
    (le_of_not_gt fun h => hnd (hzu d hd h))
  subst u
  exact ⟨rfl, le_antisymm (le_of_not_gt fun h => hnv (hze v hv h))
    (le_of_not_gt fun h => hne (hzv e he h))⟩

end PrimeGeometry.Layers
