module

public import MomentEdge

/-!
# Only the early dyadic blocks need a moment estimate

For indices at least m/log² m the variation estimate on the entire
tail is small enough. On each earlier block, Cauchy–Schwarz costs
at most the square root of the weighted second moment.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset

/-- A block holds at most R indices, each of weight at least R. -/
theorem block_abs_sq_le (m R : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ blockIndices m R, |f r|)^2 ≤ ∑ r ∈ blockIndices m R, (r:ℝ) * (f r)^2 := by
  have hsub : blockIndices m R ⊆ Ico R (2*R) :=
    fun _ hr => mem_Ico.mpr (mem_filter.mp hr).2
  have hc : (blockIndices m R).card ≤ R := by
    have := card_le_card hsub
    rw [Nat.card_Ico] at this
    omega
  calc
    _ ≤ ((blockIndices m R).card : ℝ) * ∑ r ∈ blockIndices m R, f r ^ 2 := by
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] using
        sum_mul_sq_le_sq_mul_sq (blockIndices m R) (fun _ => (1 : ℝ))
          (fun r => |f r|)
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact_mod_cast hc.trans (mem_filter.mp hr).2.1

theorem block_mass_sq_le (m R : ℕ) :
    (∑ r ∈ blockIndices m R, |bandPair (m^2) r|)^2 ≤ blockMoment m R :=
  block_abs_sq_le m R (bandPair (m^2))

/-- A single application of the variation bound controls every late row,
including a partial block that straddles the threshold. -/
theorem late_mass_le (m : ℕ) :
    ∑ r ∈ Ioc 0 (m/4) with ¬ ((r : ℕ) : ℝ) * log (m : ℝ)^2 < m, |bandPair (m^2) r| ≤
      7 * (m * log (m : ℝ)^2) := by
  let s := (Ioc 0 (m/4)).filter fun r => ¬ ((r : ℕ) : ℝ) * log (m : ℝ)^2 < m
  change ∑ r ∈ s, |bandPair (m^2) r| ≤ _
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    have ha : a ∈ s := s.min'_mem hs
    have ha₀ : 1 ≤ a := Nat.succ_le_of_lt (mem_Ioc.mp (mem_filter.mp ha).1).1
    have hcut : (m : ℝ) ≤ a * log (m : ℝ)^2 := le_of_not_gt (mem_filter.mp ha).2
    have hsub : ∀ r ∈ s, a ≤ r ∧ 4*r ≤ m := by
      intro r hr
      have := (mem_Ioc.mp (mem_filter.mp hr).1).2
      exact ⟨s.min'_le _ hr, by omega⟩
    apply le_of_mul_le_mul_left _ (show 0 < (a:ℝ) by positivity)
    refine (index_mass_bound ha₀ hsub).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg (α := ℝ) m)]
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    positivity

/-- Keep the signs, cutting at the first pair with r log² m ≥ m. -/
noncomputable def earlyPairs (m : ℕ) : ℝ :=
  ∑ r ∈ Ioc 0 (m/4) with ((r : ℕ) : ℝ) * log (m : ℝ)^2 < m, bandPair (m^2) r

theorem earlyPairs_error (m : ℕ) :
    |shortPairs m - earlyPairs m| ≤ 7 * (m * log (m : ℝ)^2) := by
  unfold shortPairs earlyPairs
  rw [← sum_filter_add_sum_filter_not _ (fun r : ℕ => (r : ℝ) * log (m : ℝ)^2 < m),
    add_sub_cancel_left]
  exact (abs_sum_le_sum_abs _ _).trans (late_mass_le m)

/-- The signed sum up to the earlier cutoff gives another equivalence. -/
theorem earlyPairs_iff_RH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
      |earlyPairs m| ≤ C * (m * log (m : ℝ)^2)) ↔ RiemannHypothesis := by
  rw [← shortPairs_iff_RH]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C+7, by positivity, fun m hm => ?_⟩
    linarith [(abs_sub_abs_le_abs_sub _ _).trans (earlyPairs_error m), h m hm]
  · rintro ⟨C,hC,h⟩
    refine ⟨C+7, by positivity, fun m hm => ?_⟩
    have ht := earlyPairs_error m
    rw [abs_sub_comm] at ht
    linarith [(abs_sub_abs_le_abs_sub _ _).trans ht, h m hm]

/-- A signed estimate per block suffices. The last block stops at the cutoff. -/
theorem RH_of_early_signed {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m i : ℕ, 2 ≤ m → (↑(2^i : ℕ) : ℝ) * log (m : ℝ)^2 < m →
      |∑ r ∈ blockIndices m (2^i) with ((r : ℕ) : ℝ) * log (m : ℝ)^2 < m,
        bandPair (m^2) r| ≤ C * (m * log (m : ℝ))) :
    RiemannHypothesis := by
  refine earlyPairs_iff_RH.mp ⟨3*C, by positivity, fun m hm => ?_⟩
  have hl := log_natCast_nonneg m
  unfold earlyPairs
  rw [sum_filter, sum_blockIndices]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (Nat.log 2 m + 1), C * (m * log (m : ℝ)) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : (↑(2^i : ℕ) : ℝ) * log (m : ℝ)^2 < m
      · simpa only [sum_filter] using h m i hm hi
      · have hz (r : ℕ) (hr : r ∈ blockIndices m (2^i)) :
            ¬ (r : ℝ) * log (m : ℝ)^2 < m := by
          have hle : (↑(2^i : ℕ) : ℝ) ≤ r := by exact_mod_cast (mem_filter.mp hr).2.1
          exact fun ht => hi ((mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans_lt ht)
        rw [sum_eq_zero (fun r hr => ite_eq_right (hz r hr)), abs_zero]
        positivity
    _ ≤ (3 * log (m : ℝ)) * (C * (m * log (m : ℝ))) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (block_count_le hm) (by positivity)
    _ = _ := by ring

/-- The sum of absolute values on the whole block dominates the
signed sum on its initial segment. -/
theorem RH_of_early_block_mass {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m i : ℕ, 2 ≤ m → (↑(2^i : ℕ) : ℝ) * log (m : ℝ)^2 < m →
      ∑ r ∈ blockIndices m (2^i), |bandPair (m^2) r| ≤ C * (m * log (m : ℝ))) :
    RiemannHypothesis := by
  apply RH_of_early_signed hC
  intro m i hm hi
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h m i hm hi))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _

/-- The weighted estimate is needed only for blocks starting below m/log² m. -/
theorem RH_of_early_blocks {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m i : ℕ, 2 ≤ m → (↑(2^i : ℕ) : ℝ) * log (m : ℝ)^2 < m →
      blockMoment m (2^i) ≤ C * ((m : ℝ)^2 * log (m : ℝ)^2)) :
    RiemannHypothesis := by
  apply RH_of_early_block_mass (C := √C) (sqrt_nonneg _)
  intro m i hm hi
  have := log_natCast_nonneg m
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt hC, mul_pow]
  exact (block_mass_sq_le _ _).trans (h m i hm hi)

end PrimeGeometry.Layers
