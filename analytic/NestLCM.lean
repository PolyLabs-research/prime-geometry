module

public import NestPowers
public import Mathlib.Data.Nat.Squarefree

/-!
# Which prime powers can the nested intervals share?

The increment of ψ is the logarithm of an integer LCM quotient. In
one shell no prime enters twice. Even across two neighbouring shells
only primes smaller than four can enter twice, including at the cut.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset

def nestEnd (m A p l : ℕ) := m^2 / min (p*2^l) A

def nestRatio (a b : ℕ) := Nat.lcmUpto b / Nat.lcmUpto a

private theorem nest_dvd {a b : ℕ} (hab : a ≤ b) : Nat.lcmUpto a ∣ Nat.lcmUpto b := by
  apply Finset.lcm_dvd
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨h₁,h₂.trans hab⟩)

private theorem nest_ne {a b : ℕ} (hab : a ≤ b) : nestRatio a b ≠ 0 := by
  have h := Nat.mul_div_cancel' (nest_dvd hab)
  intro hz
  unfold nestRatio at hz
  rw [hz,mul_zero] at h
  exact Nat.lcmUpto_ne_zero b h.symm

theorem nest_end_bounds (m A p l : ℕ) (hA : 1 ≤ A) (hp : 1 ≤ p) :
    nestEnd m A p (l+1) ≤ nestEnd m A p l ∧
    nestEnd m A p l / 2 ≤ nestEnd m A p (l+1) := by
  unfold nestEnd
  rw [pow_succ 2 l, ← Nat.mul_assoc, Nat.div_div_eq_div_mul]
  have h : 0 < p*2^l := by positivity
  constructor <;> apply Nat.div_le_div_left <;> omega

/-- The log increment is exact even when a shell is empty or clipped. -/
theorem nest_lcm (m A p l : ℕ) (hA : 1 ≤ A) (hp : 1 ≤ p) :
    let a := nestEnd m A p (l+1)
    let b := nestEnd m A p l
    nestDelta A p l (nestPsi m) = log (nestRatio a b) - ((b:ℝ) - a) := by
  intro a b
  have hab : a ≤ b := (nest_end_bounds m A p l hA hp).1
  have eq : Nat.lcmUpto a * nestRatio a b = Nat.lcmUpto b :=
    Nat.mul_div_cancel' (nest_dvd hab)
  have heq : log (Nat.lcmUpto b) = log (Nat.lcmUpto a) + log (nestRatio a b) := by
    rw [← eq, Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero a))
      (Nat.cast_ne_zero.mpr (nest_ne hab))]
  change Chebyshev.psi b - b - (Chebyshev.psi a - a) = _
  rw [Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi_eq_log_lcmUpto, heq]
  ring

/-- If b/q ≤ a with integer division, (a,b] holds at most one power of q. -/
theorem nest_lcm_once {a b q : ℕ} (hab : a ≤ b) (hq : q.Prime) (hs : b / q ≤ a) :
    (nestRatio a b).factorization q ≤ 1 := by
  rw [nestRatio, Nat.factorization_div (nest_dvd hab), Finsupp.tsub_apply,
    Nat.factorization_lcmUpto _ hq, Nat.factorization_lcmUpto _ hq]
  by_cases hb : b = 0
  · simp [hb]
  have ht : b < q^(Nat.log q a + 2) := by
    rw [pow_succ]
    exact ((Nat.div_lt_iff_lt_mul hq.pos).mp (Nat.lt_succ_of_le hs)).trans_le
      (Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self hq.one_lt a))
  have := Nat.log_lt_of_lt_pow hb ht
  omega

theorem nest_squarefree (m A p l : ℕ) (hA : 1 ≤ A) (hp : 1 ≤ p) :
    Squarefree (nestRatio (nestEnd m A p (l+1)) (nestEnd m A p l)) := by
  obtain ⟨hab,hs⟩ := nest_end_bounds m A p l hA hp
  apply (Nat.squarefree_iff_factorization_le_one (nest_ne hab)).mpr
  intro q
  by_cases hq : q.Prime
  · exact nest_lcm_once hab hq ((Nat.div_le_div_left hq.two_le (by decide)).trans hs)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _

theorem nest_adjacent (m A p l : ℕ) (hA : 1 ≤ A) (hp : 1 ≤ p) {q : ℕ} (hq : q.Prime) :
    let a := nestEnd m A p (l+2)
    let b := nestEnd m A p (l+1)
    let c := nestEnd m A p l
    q ∣ nestRatio a b → q ∣ nestRatio b c → q < 4 := by
  intro a b c h₁ h₂
  obtain ⟨hbc,hc⟩ := nest_end_bounds m A p l hA hp
  obtain ⟨hab,hb⟩ := nest_end_bounds m A p (l+1) hA hp
  have h : nestRatio a b * nestRatio b c = nestRatio a c := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.lcmUpto_pos a)
    unfold nestRatio
    rw [← mul_assoc, Nat.mul_div_cancel' (nest_dvd hab),
      Nat.mul_div_cancel' (nest_dvd hbc), Nat.mul_div_cancel' (nest_dvd (hab.trans hbc))]
  by_contra! hn
  have hs : c / 4 ≤ a := by
    change c / (2*2) ≤ a
    rw [← Nat.div_div_eq_div_mul]
    exact (Nat.div_le_div_right hc).trans hb
  have ht := nest_lcm_once (hab.trans hbc) hq ((Nat.div_le_div_left hn (by decide)).trans hs)
  rw [← h,Nat.factorization_mul (nest_ne hab) (nest_ne hbc),Finsupp.add_apply] at ht
  have h₃ := hq.factorization_pos_of_dvd (nest_ne hab) h₁
  have h₄ := hq.factorization_pos_of_dvd (nest_ne hbc) h₂
  omega

end PrimeGeometry.Layers
