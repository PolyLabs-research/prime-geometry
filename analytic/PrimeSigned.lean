module

public import PrimeBlocks
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Replacing staircase growth by prime growth in the signed sum -/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset

/-- Keep the signs and the same row cutoff as in `earlyPairs`. -/
noncomputable def earlyPrimePairs (m : ℕ) : ℝ :=
  ∑ r ∈ Ioc 0 (m/4) with ((r : ℕ) : ℝ) * log (m : ℝ)^2 < m, primePair (m^2) r

private theorem early_count {s : Finset ℕ} {m : ℕ}
    (hs : ∀ r ∈ s, 0 < r ∧ (r : ℝ) * log (m : ℝ)^2 < m) :
    (s.card : ℝ) * log (m : ℝ)^2 ≤ m := by
  by_cases he : s.Nonempty
  · have hsub : s ⊆ Ioc 0 (s.max' he) :=
      fun r hr => mem_Ioc.mpr ⟨(hs r hr).1, s.le_max' r hr⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at hcard
    refine le_trans ?_ (hs _ (s.max'_mem he)).2.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
  · simp [not_nonempty_iff_eq_empty.mp he]

/-- Telescope the higher prime powers once over the entire interval.
The cutoff absorbs the per-row log-squared cost of the LCM correction. -/
theorem earlyPrimePairs_abs_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
      ∑ r ∈ Ioc 0 (m/4) with ((r : ℕ) : ℝ) * log (m : ℝ)^2 < m,
        |bandPair (m^2) r - primePair (m^2) r| ≤ C * m := by
  obtain ⟨A,hA,h⟩ := powerGap_bound
  refine ⟨A + 96, by positivity, fun m _ => ?_⟩
  let s := (Ioc 0 (m/4)).filter fun r : ℕ => (r : ℝ) * log (m : ℝ)^2 < m
  have hs (r : ℕ) (hr : r ∈ s) : 0 < r ∧ r ≤ m/4 := mem_Ioc.mp (mem_filter.mp hr).1
  have hg : ∑ r ∈ s, |contrast powerGap (m^2) r| ≤ A * m := by
    have hsub : s ⊆ Ico 1 (m/4+1) := by
      intro r hr
      have := hs r hr
      exact mem_Ico.mpr (by omega)
    calc
      _ ≤ ∑ r ∈ Ico 1 (m/4+1), |contrast powerGap (m^2) r| :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ ≤ powerGap (m^2/(4*1-1)) :=
        (contrast_variation_Ico powerGap_mono le_rfl (by omega)).trans
          (sub_le_self _ (powerGap_nonneg _))
      _ ≤ _ := by
        simpa using h m 1 (m^2/(4*1-1)) (by rw [one_mul]; exact Nat.div_le_self _ _)
  have hl : ∑ r ∈ s, |contrast (fun k => log (stairLoss k)) (m^2) r| ≤ 96 * m := by
    have hc := early_count (m := m) (s := s) fun r hr =>
      ⟨(hs r hr).1, (mem_filter.mp hr).2⟩
    calc
      _ ≤ ∑ _r ∈ s, 96 * log (m : ℝ)^2 := by
        refine sum_le_sum fun r hr => ?_
        have := hs r hr
        exact loss_contrast_step (by omega) (by omega)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        linarith only [hc]
  rw [add_mul]
  refine le_trans ?_ (add_le_add hg hl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [bandPair_sub_primePair]
  exact abs_sub _ _

/-- The signed replacement costs at most a constant times m. -/
theorem earlyPrimePairs_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
      |earlyPairs m - earlyPrimePairs m| ≤ C * m := by
  obtain ⟨C,hC,h⟩ := earlyPrimePairs_abs_error
  refine ⟨C,hC,fun m hm => ?_⟩
  rw [earlyPairs, earlyPrimePairs, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (h m hm)

/-- At the square-root log-squared scale the two criteria agree. -/
theorem earlyPrimePairs_iff_RH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
      |earlyPrimePairs m| ≤ C * (m * log (m : ℝ)^2)) ↔ RiemannHypothesis := by
  obtain ⟨A,hA,h⟩ := earlyPrimePairs_error
  have hd (m : ℕ) (hm : 2 ≤ m) :
      |earlyPairs m - earlyPrimePairs m| ≤ 4*A * (m * log (m : ℝ)^2) := by
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hl : 1/2 ≤ log (m : ℝ) := by linarith [log_two_gt_d9, log_le_log (by norm_num) hm']
    have ht : 1 ≤ 4 * log (m : ℝ)^2 := by nlinarith
    linarith only [h m hm, mul_le_mul_of_nonneg_left ht (show 0 ≤ A * (m : ℝ) by positivity)]
  rw [← earlyPairs_iff_RH]
  constructor
  · rintro ⟨C,hC,hp⟩
    refine ⟨C+4*A, by positivity, fun m hm => ?_⟩
    linarith [(abs_sub_abs_le_abs_sub _ _).trans (hd m hm), hp m hm]
  · rintro ⟨C,hC,hp⟩
    refine ⟨C+4*A, by positivity, fun m hm => ?_⟩
    have ht := hd m hm
    rw [abs_sub_comm] at ht
    linarith [(abs_sub_abs_le_abs_sub _ _).trans ht, hp m hm]

end PrimeGeometry.Layers
