module

public import FrontSum
import Mathlib.Data.Nat.Squarefree

/-!
# Two squarefree integers in a short interval

Exclude every multiple of a prime square in (x, x+h]. Multiples of
p² cost at most h/p² + 1 slots. The reciprocal squares consume at
most three quarters of the length, leaving the other quarter to
cover the integer endpoints and the two required survivors.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private def squareMultiples (x h p : ℕ) : Finset ℕ :=
  (Ioc (x/p^2) ((x+h)/p^2)).image fun k => k*p^2

private theorem squareMultiples_bound (x h p : ℕ) (hp : 0 < p) :
    ((squareMultiples x h p).card : ℝ) ≤ (h:ℝ) * (1/(p:ℝ)^2) + 1 := by
  have hd : (↑(x+h : ℕ) : ℝ) ≥ (p:ℝ)^2 * (↑((x+h)/p^2) : ℝ) := by
    exact_mod_cast Nat.mul_div_le (x+h) (p^2)
  have hu : (x:ℝ) < (p:ℝ)^2 * ((↑(x/p^2) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ x (show 0 < p^2 by positivity)
  have he : x/p^2 ≤ (x+h)/p^2 := Nat.div_le_div_right (by omega)
  unfold squareMultiples
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [Nat.card_Ioc, Nat.cast_sub he, ← mul_div_assoc, mul_one, ← sub_le_iff_le_add,
      le_div_iff₀ (by positivity)]
  rw [Nat.cast_add] at hd
  linarith only [hd, hu]

private theorem bad_count (x h y : ℕ) :
    (((Nat.primesLE y).biUnion (squareMultiples x h)).card : ℝ) ≤
      (h:ℝ) * (3/4) + Nat.primeCounting y := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE y, ((h:ℝ) * (1/(p:ℝ)^2) + 1) :=
      sum_le_sum fun p hp => squareMultiples_bound x h p (Nat.prime_of_mem_primesLE hp).pos
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, Nat.primesLE_card_eq_primeCounting, nsmul_eq_mul,
        mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_left (reciprocal_square_sum y) (by positivity)) le_rfl

private theorem survivor {x h y n : ℕ} (ht : x+h ≤ y^2)
    (hn : n ∈ Ioc x (x+h) \ (Nat.primesLE y).biUnion (squareMultiples x h)) :
    x < n ∧ n ≤ x+h ∧ Squarefree n := by
  obtain ⟨hin, hout⟩ := mem_sdiff.mp hn
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hin
  refine ⟨hl, hu, Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  intro p hp hd
  rw [← sq] at hd
  have hp' : 0 < p^2 := pow_pos hp.pos _
  have hpy : p ≤ y := by
    have hsq := (Nat.le_of_dvd (by omega : 0 < n) hd).trans (hu.trans ht)
    nlinarith only [hsq]
  apply hout
  refine mem_biUnion.mpr ⟨p, Nat.mem_primesLE.mpr ⟨hpy,hp⟩,
    mem_image.mpr ⟨n / p^2, mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hu⟩, Nat.div_mul_cancel hd⟩⟩
  rwa [Nat.div_lt_iff_lt_mul hp', Nat.div_mul_cancel hd]

/-- Two distinct squarefree survivors, in increasing order. -/
theorem two_squarefree (x h y : ℕ) (ht : x+h ≤ y^2) (hs : 4*Nat.primeCounting y + 8 ≤ h) :
    ∃ d e : ℕ, x < d ∧ d < e ∧ e ≤ x+h ∧ Squarefree d ∧ Squarefree e := by
  let bad := (Nat.primesLE y).biUnion (squareMultiples x h)
  have hb : bad.card + 2 ≤ h := by
    have hs' : 4*(Nat.primeCounting y : ℝ) + 8 ≤ h := by exact_mod_cast hs
    have hb' : (bad.card : ℝ) + 2 ≤ h := by
      unfold bad
      linarith only [hs', bad_count x h y]
    exact_mod_cast hb'
  have hc : 1 < (Ioc x (x+h) \ bad).card := by
    have hd := le_card_sdiff bad (Ioc x (x+h))
    rw [Nat.card_Ioc] at hd
    omega
  obtain ⟨d,hd,e,he,hne⟩ := one_lt_card.mp hc
  obtain ⟨hd₁, hd₂, hd₃⟩ := survivor ht hd
  obtain ⟨he₁, he₂, he₃⟩ := survivor ht he
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨d,e,hd₁,hlt,he₂,hd₃,he₃⟩
  · exact ⟨e,d,he₁,hgt,hd₂,he₃,hd₃⟩

end PrimeGeometry.Layers
