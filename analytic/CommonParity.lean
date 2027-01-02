module

public import UpperWeights
public import Mathlib.Data.Nat.PadicValNat

/-!
# Cancelling cross terms from two different powers of two

If u has more factors of two than v, multiply u by the odd part of v.
The resulting shift is an odd number of u-steps and an even number of
v-steps. It reverses the product of the two alternating signals.
-/

public section

namespace PrimeGeometry.Layers

/-- Positive widths up to U occupy at most 1 + log₂ U classes. -/
theorem two_order_le (u : ℕ) (hu : 1 ≤ u) : padicValNat 2 u ≤ Nat.log 2 u :=
  Nat.le_log_of_pow_le (by decide) (Nat.le_of_dvd hu pow_padicValNat_dvd)

private theorem full_period (f : ℕ → ℝ) (u : ℕ) (hf : ∀ x, f (x+u) = -f x) (x n : ℕ) :
    f (x+u*(2*n)) = f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Nat.mul_add, Nat.mul_two, ← Nat.add_assoc, ← Nat.add_assoc,
      hf, hf, neg_neg, ih]

private theorem larger_flip (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hlt : padicValNat 2 v < padicValNat 2 u) (f g : ℕ → ℝ)
    (hf : ∀ x, f (x+u) = -f x) (hg : ∀ x, g (x+v) = -g x) :
    ∃ w : ℕ, 1 ≤ w ∧ w ≤ u*v ∧ ∀ x, f (x+w) * g (x+w) = -(f x * g x) := by
  have hn := Nat.not_dvd_divMaxPow (by decide : 1 < 2) (by omega : v ≠ 0)
  have hp : 1 ≤ v.divMaxPow 2 := by omega
  have hq : v.divMaxPow 2 ≤ v :=
    Nat.le_of_dvd hv ⟨_, (Nat.divMaxPow_mul_pow_padicValNat 2 v).symm⟩
  refine ⟨u * v.divMaxPow 2, Nat.mul_pos hu hp, Nat.mul_le_mul_left u hq, ?_⟩
  intro x
  obtain ⟨k,hk⟩ : 2 ^ (padicValNat 2 v + 1) ∣ u :=
    (pow_dvd_pow 2 hlt).trans pow_padicValNat_dvd
  have hg' : g (x+u*v.divMaxPow 2) = g x := by
    have he : u*v.divMaxPow 2 = v*(2*k) := by
      calc
        _ = (2 ^ padicValNat 2 v * v.divMaxPow 2) * (2*k) := by rw [hk, pow_succ]; ring
        _ = _ := by rw [Nat.pow_padicValNat_mul_divMaxPow]
    rw [he, full_period g v hg]
  have hf' : f (x+u*v.divMaxPow 2) = -f x := by
    obtain ⟨l,hl⟩ : ∃ l, v.divMaxPow 2 = 2*l+1 := ⟨v.divMaxPow 2 / 2, by omega⟩
    rw [hl, Nat.mul_succ, ← Nat.add_assoc, hf, full_period f u hf]
  rw [hf', hg', neg_mul]

/-- Widths with different two-adic valuations admit a common shift at
most their product which negates the cross term at every offset. -/
theorem cross_flip (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hne : padicValNat 2 u ≠ padicValNat 2 v) (f g : ℕ → ℝ)
    (hf : ∀ x, f (x+u) = -f x) (hg : ∀ x, g (x+v) = -g x) :
    ∃ w : ℕ, 1 ≤ w ∧ w ≤ u*v ∧ ∀ x, f (x+w) * g (x+w) = -(f x * g x) := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨w,hw,hw',hfg⟩ := larger_flip v u hv hu h g f hg hf
    refine ⟨w, hw, hw'.trans_eq (Nat.mul_comm _ _), fun x => ?_⟩
    rw [mul_comm, hfg x, mul_comm (g x)]
  · exact larger_flip u v hu hv h f g hf hg

end PrimeGeometry.Layers
