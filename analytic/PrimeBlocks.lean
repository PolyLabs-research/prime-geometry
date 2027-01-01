module

public import MomentCut
public import PrimeGap
public import LossVariation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Removing higher prime powers from a block

Their total variation in a block is O(m / √R). The staircase correction
has a different bound, O(log² m) per pair. In both cases the weighted
sum of squares is O(m²) on blocks starting below m/log² m.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset

noncomputable def primeError (k : ℕ) : ℝ :=
  Chebyshev.theta k + Chebyshev.theta ↑(2*k : ℕ) - 3*k

noncomputable def primePair (n r : ℕ) : ℝ := contrast primeError n r

/-- The exact discrepancy separates the higher prime powers from the LCM correction. -/
theorem bandPair_sub_primePair (n r : ℕ) :
    bandPair n r - primePair n r =
      contrast powerGap n r - contrast (fun k => log (stairLoss k)) n r := by
  have he : (fun k => stairError k - primeError k) =
      (fun k => powerGap k - log (stairLoss k)) := by
    funext k
    unfold stairError primeError powerGap
    linarith only [staircase_psi k]
  change contrast stairError n r - contrast primeError n r = _
  rw [← contrast_sub, he, contrast_sub]

private theorem weighted_sub (s : Finset ℕ) (f g : ℕ → ℝ) :
    ∑ r ∈ s, (r:ℝ) * (f r - g r)^2 ≤
      2 * (∑ r ∈ s, (r:ℝ) * (f r)^2) + 2 * (∑ r ∈ s, (r:ℝ) * (g r)^2) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sq_nonneg (f r + g r))]

/-- A monotone contribution with a square-root bound is small on every block. -/
theorem powerGap_moment : ∃ A : ℝ, 0 ≤ A ∧ ∀ m R : ℕ, 1 ≤ R →
    ∑ r ∈ blockIndices m R, (r:ℝ) * (contrast powerGap (m^2) r)^2 ≤ A * (m:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := powerGap_bound
  refine ⟨2*C^2, by positivity, fun m R hR => ?_⟩
  let f := contrast powerGap (m^2)
  have hdiv : R * (m^2 / (4*R-1)) ≤ m^2 :=
    (Nat.mul_le_mul_right _ (by omega : R ≤ 4*R-1)).trans (Nat.mul_div_le _ _)
  have hb : √(R:ℝ) * (∑ r ∈ blockIndices m R, |f r|) ≤ C * m :=
    (mul_le_mul_of_nonneg_left (contrast_variation powerGap_mono powerGap_nonneg hR)
      (sqrt_nonneg _)).trans (h _ _ _ hdiv)
  calc
    _ ≤ 2*(R:ℝ) * (∑ r ∈ blockIndices m R, |f r|^2) := by
      rw [mul_sum]
      refine sum_le_sum fun r hr => ?_
      rw [sq_abs]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_filter.mp hr).2.2.le)
        (sq_nonneg _)
    _ ≤ 2*(R:ℝ) * (∑ r ∈ blockIndices m R, |f r|)^2 :=
      mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg fun r _ => abs_nonneg _) (by positivity)
    _ ≤ _ := by
      have hp := pow_le_pow_left₀ (by positivity) hb 2
      rw [mul_pow, sq_sqrt (by positivity)] at hp
      linarith only [hp]

theorem loss_moment {m R : ℕ} (hR : 1 ≤ R)
    (hc : (R:ℝ) * log (m:ℝ)^2 < m) :
    ∑ r ∈ blockIndices m R, (r:ℝ) * (contrast (fun k => log (stairLoss k)) (m^2) r)^2 ≤
      (2*96^2) * (m:ℝ)^2 := by
  let f := contrast (fun k => log (stairLoss k)) (m^2)
  calc
    _ ≤ 2*96*(m:ℝ) * (∑ r ∈ blockIndices m R, |f r|) := by
      rw [mul_sum]
      refine sum_le_sum fun r hr => ?_
      have hu := (mem_Ioc.mp (mem_filter.mp hr).1).2
      have hs : |f r| ≤ 96 * log (m:ℝ)^2 :=
        loss_contrast_step (hR.trans (mem_filter.mp hr).2.1) (by omega)
      have ht : (r:ℝ) ≤ 2*R := by exact_mod_cast (mem_filter.mp hr).2.2.le
      have hh : (r:ℝ) * |f r| ≤ 2*96*(m:ℝ) := by
        linarith only [hc, mul_le_mul ht hs (abs_nonneg _) (by positivity)]
      change (r:ℝ) * (f r)^2 ≤ _
      rw [← sq_abs, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (loss_contrast_bound hR hc)
        (show 0 ≤ 2*96*(m:ℝ) by positivity)]

/-- Error in replacing all staircase pairs on one early block by prime pairs. -/
theorem prime_block_error : ∃ A : ℝ, 0 ≤ A ∧ ∀ m R : ℕ, 2 ≤ m → 1 ≤ R →
    (R:ℝ) * log (m:ℝ)^2 < m →
    ∑ r ∈ blockIndices m R, (r:ℝ) * (bandPair (m^2) r - primePair (m^2) r)^2 ≤
      A * (m:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := powerGap_moment
  refine ⟨2*C + 4*96^2, by positivity, fun m R _ hR hc => ?_⟩
  simp_rw [bandPair_sub_primePair]
  refine (weighted_sub _ _ _).trans ?_
  linarith only [h m R hR, loss_moment hR hc]

/-- The requested constant is independent of both the square and the block. -/
def EarlyMomentBound (p : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m i : ℕ, 2 ≤ m → (↑(2^i : ℕ) : ℝ) * log (m:ℝ)^2 < m →
    ∑ r ∈ blockIndices m (2^i), (r:ℝ) * (p (m^2) r)^2 ≤ C * ((m:ℝ)^2 * log (m:ℝ)^2)

private theorem transfer_moment (p q : ℕ → ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ m R : ℕ, 2 ≤ m → 1 ≤ R → (R:ℝ) * log (m:ℝ)^2 < m →
      ∑ r ∈ blockIndices m R, (r:ℝ) * (p (m^2) r - q (m^2) r)^2 ≤ A * (m:ℝ)^2)
    (hp : EarlyMomentBound p) : EarlyMomentBound q := by
  obtain ⟨C,hC,hp⟩ := hp
  refine ⟨2*C + 8*A, by positivity, fun m i hm hi => ?_⟩
  have h₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 1/2 ≤ log (m:ℝ) := by linarith [log_two_gt_d9, log_le_log (by norm_num) h₂]
  have hs : 1/4 ≤ log (m:ℝ)^2 := by nlinarith
  have ht := weighted_sub (blockIndices m (2^i)) (p (m^2))
    (fun r => p (m^2) r - q (m^2) r)
  simp only [sub_sub_cancel] at ht
  refine ht.trans ?_
  linarith only [hp m i hm hi, h m (2^i) hm (Nat.one_le_pow i 2 (by decide)) hi,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ A * (m:ℝ)^2 by positivity)]

/-- The early block estimate is unchanged by passing to primes alone. -/
theorem prime_blocks_iff : EarlyMomentBound bandPair ↔ EarlyMomentBound primePair := by
  obtain ⟨A,hA,h⟩ := prime_block_error
  refine ⟨transfer_moment _ _ hA h, transfer_moment _ _ hA ?_⟩
  intro m R hm hR hc
  have hs (r : ℕ) : (primePair (m^2) r - bandPair (m^2) r)^2 =
      (bandPair (m^2) r - primePair (m^2) r)^2 := by ring
  simp_rw [hs]
  exact h m R hm hR hc

theorem RH_of_prime_blocks (h : EarlyMomentBound primePair) : RiemannHypothesis := by
  obtain ⟨C,hC,hb⟩ := prime_blocks_iff.mpr h
  exact RH_of_early_blocks hC hb

end PrimeGeometry.Layers
