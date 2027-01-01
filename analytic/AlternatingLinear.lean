module

public import AlternatingFloor
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Linear term in the alternating quotient sum

Split after `2s` terms, where `s = ⌊√n⌋`. Replacing each initial quotient
by real division costs at most one. The resulting alternating harmonic
sum is `n * (H(2s) - H(s))`, and the decreasing tail of the original
sum costs at most its first quotient.
-/

public section

namespace PrimeGeometry.Layers

open Finset Real

private theorem decreasing_tail (f : ℕ → ℝ) (hp : ∀ i, 0 ≤ f i) (hf : Antitone f)
    (m : ℕ) :
    0 ≤ ∑ i ∈ range m, (-1 : ℝ)^i * f i ∧
    ∑ i ∈ range m, (-1 : ℝ)^i * f i ≤ f 0 := by
  induction m generalizing f with
  | zero => simp [hp]
  | succ m ih =>
    have hg : Antitone (fun i => f (i+1)) := fun _ _ h => hf (Nat.succ_le_succ h)
    obtain ⟨hl, hu⟩ := ih (fun i => f (i+1)) (fun i => hp _) hg
    rw [sum_range_succ']
    simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib, pow_zero, one_mul]
    have h := hf (show 0 ≤ 0+1 by decide)
    constructor <;> linarith

private theorem harmonic_block {s : ℕ} (hs : 1 ≤ s) :
    |((harmonic (2*s) : ℝ) - harmonic s) - log 2| ≤ (s : ℝ)⁻¹ := by
  have hsp : 0 < (s : ℝ) := by exact_mod_cast hs
  have hi := strictAnti_eulerMascheroniSeq'.antitone (by omega : s ≤ 2*s)
  have lo := (eulerMascheroniSeq_lt_eulerMascheroniSeq' s (2*s)).le
  simp only [eulerMascheroniSeq', eulerMascheroniSeq, show 2*s ≠ 0 by omega,
    show s ≠ 0 by omega, ite_false, Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num : (2:ℝ) ≠ 0)
    hsp.ne'] at hi lo
  have hlog := log_le_sub_one_of_pos (by positivity : 0 < ((s:ℝ)+1)/s)
  rw [log_div (by positivity) hsp.ne', add_div, div_self hsp.ne', one_div] at hlog
  rw [abs_le]
  constructor <;> linarith [inv_pos.mpr hsp]

private theorem alt_harmonic (s : ℕ) :
    (∑ i ∈ range (2*s), (-1 : ℝ)^i * (↑(i+1) : ℝ)⁻¹) =
      (harmonic (2*s) : ℝ) - harmonic s := by
  have h (m : ℕ) : (∑ d ∈ Ioc 0 m, (d : ℝ)⁻¹) = harmonic m := by
    have he : Ioc 0 m = Icc 1 m := by ext; simp; omega
    rw [he, harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [← alternating_prefix (fun d => (d : ℝ)⁻¹), h, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      ← h s, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  push_cast
  rw [mul_inv_rev]
  ring

private theorem quotient_rounding (n : ℕ) {m : ℕ} (hm : 0 < m) :
    |(↑(n / m) : ℝ) - n * (m : ℝ)⁻¹| ≤ 1 := by
  rw [← div_eq_mul_inv, abs_sub_le_iff]
  have hlo : (↑(n / m) : ℝ) ≤ n / (m : ℝ) := Nat.cast_div_le
  have hhi : (n : ℝ) < ↑(n / m) * (m : ℝ) + m := by
    exact_mod_cast Nat.lt_div_mul_add hm
  have hdiv : (n : ℝ) / m < ↑(n / m) + (1 : ℝ) := by
    rw [div_lt_iff₀ (by positivity), add_mul, one_mul]
    exact hhi
  constructor <;> linarith

private theorem initial_terms (n s : ℕ) :
    |(∑ i ∈ range (2*s), (-1 : ℝ)^i * ↑(n / (i+1))) -
       (n : ℝ) * ((harmonic (2*s) : ℝ) - harmonic s)| ≤ 2 * (s : ℝ) := by
  rw [← alt_harmonic, Finset.mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (2*s), (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [mul_left_comm (n : ℝ) ((-1)^i), ← mul_sub, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul]
      exact quotient_rounding n (Nat.succ_pos i)
    _ = _ := by simp

private theorem tail_bound {n s : ℕ} (hs : 1 ≤ s) (hk : 2*s ≤ n) :
    |alt n (fun j => (j : ℝ)) -
      (∑ i ∈ range (2*s), (-1 : ℝ)^i * ↑(n / (i+1)))| ≤ (n : ℝ) / s := by
  let f (i : ℕ) : ℝ := ↑(n / (2*s+i+1))
  have hf : Antitone f := by
    intro a b hab
    exact Nat.cast_le.mpr (Nat.div_le_div_left (by omega) (by omega))
  obtain ⟨hl, hu⟩ := decreasing_tail f (fun i => Nat.cast_nonneg _) hf (n-2*s)
  rw [alt_eq]
  have hsplit := sum_range_add (fun i : ℕ => (-1 : ℝ)^i * ↑(n / (i+1))) (2*s) (n-2*s)
  rw [Nat.add_sub_of_le hk] at hsplit
  rw [hsplit, add_sub_cancel_left]
  have he : (-1:ℝ)^(2*s) = 1 := by rw [pow_mul]; norm_num
  simp only [pow_add, he, one_mul]
  rw [abs_of_nonneg hl]
  exact hu.trans ((Nat.cast_le.mpr (Nat.div_le_div_left (by omega : s ≤ 2*s+0+1) hs)).trans
    Nat.cast_div_le)

private theorem linear_at_cut {n s : ℕ} (hs : 1 ≤ s) (hk : 2*s ≤ n) :
    |alt n (fun j => (j : ℝ)) - (n : ℝ) * log 2| ≤
      2 * (s : ℝ) + 2 * ((n : ℝ) / s) := by
  have hh : |(n : ℝ) * ((harmonic (2*s) : ℝ) - harmonic s) - (n : ℝ) * log 2| ≤
      (n : ℝ) / s := by
    rw [← mul_sub, abs_mul, Nat.abs_cast, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (harmonic_block hs) (Nat.cast_nonneg _)
  have hstart := (abs_sub_le _ _ _).trans (add_le_add (initial_terms n s) hh)
  exact (abs_sub_le _ _ _).trans ((add_le_add (tail_bound hs hk) hstart).trans (by linarith))

/-- The alternating sum of integer quotients has main term `n log 2` and
an explicit square-root error. -/
theorem alt_linear_bound {n : ℕ} (hn : 1 ≤ n) :
    |alt n (fun j => (j : ℝ)) - (n : ℝ) * Real.log 2| ≤ 4 * (↑n.sqrt + 1 : ℝ) := by
  rcases eq_or_lt_of_le hn with h | h
  · subst n
    rw [alt_eq]
    norm_num [abs_le]
    constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hs : 1 ≤ n.sqrt := Nat.sqrt_pos.mpr hn
  have hk : 2*n.sqrt ≤ n := by
    rcases eq_or_lt_of_le hs with h₁ | h₁
    · omega
    · nlinarith [Nat.sqrt_le' n]
  have hb : (n : ℝ) / n.sqrt ≤ n.sqrt + (2 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show n ≤ (n.sqrt + 2) * n.sqrt by
      have hlt := Nat.lt_succ_sqrt n
      rw [Nat.succ_eq_add_one] at hlt
      nlinarith)
  exact (linear_at_cut hs hk).trans (by linarith)

end PrimeGeometry.Layers
