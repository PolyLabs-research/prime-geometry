module

public import FirstDilation

/-!
# Removing any fixed number of smaller comparisons

The alternating sum taken at height ⌊n/r⌋ has coefficient one at r
and no coefficients below r. Subtracting a multiple of it removes
the comparison at r without disturbing any earlier comparison.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset

/-- A copy of the alternating signs supported on multiples of r. -/
noncomputable def dilatedSign (r d : ℕ) : ℝ :=
  if r ∣ d then (-1 : ℝ)^(d/r - 1) else 0

private theorem dilatedSign_le (r d : ℕ) : |dilatedSign r d| ≤ 1 := by
  unfold dilatedSign
  split_ifs <;> simp [abs_pow]

private theorem dilatedSign_self {r : ℕ} (hr : 0 < r) : dilatedSign r r = 1 := by
  simp [dilatedSign, Nat.div_self hr]

private theorem dilatedSign_zero {r d : ℕ} (hd : 0 < d) (h : d < r) : dilatedSign r d = 0 := by
  exact ite_eq_right (fun hrd => (Nat.le_of_dvd hd hrd).not_gt h)

theorem alt_at_multiple (f : ℕ → ℝ) (n r : ℕ) (hr : 0 < r) :
    ∑ i ∈ range n, dilatedSign r (i+1) * f (n/(i+1)) = alt (n/r) f := by
  simp only [dilatedSign, ite_mul, zero_mul, ← sum_filter, alt_eq]
  have hrev {i : ℕ} (hi : r ∣ i+1) : (i+1)/r - 1 + 1 = (i+1)/r :=
    Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hi) hr)
  have hfw (j : ℕ) : r*(j+1) - 1 + 1 = r*(j+1) :=
    Nat.sub_add_cancel (Nat.mul_pos hr (Nat.succ_pos _))
  refine sum_bij' (fun i _ => (i+1)/r - 1) (fun j _ => r*(j+1) - 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi, hri⟩ := mem_filter.mp hi
    rw [mem_range] at hi ⊢
    exact Nat.succ_le_iff.mp (by rw [Nat.succ_eq_add_one, hrev hri]; exact Nat.div_le_div_right hi)
  · intro j hj
    have hj' : (j+1)*r ≤ n := (Nat.le_div_iff_mul_le hr).mp (mem_range.mp hj)
    rw [mul_comm] at hj'
    rw [mem_filter, mem_range, hfw]
    exact ⟨Nat.succ_le_iff.mp (by rw [Nat.succ_eq_add_one, hfw]; exact hj'), dvd_mul_right _ _⟩
  · intro i hi
    have hri := (mem_filter.mp hi).2
    rw [hrev hri, Nat.mul_div_cancel' hri, Nat.add_sub_cancel]
  · intro j _
    rw [hfw, Nat.mul_div_cancel_left _ hr, Nat.add_sub_cancel]
  · intro i hi
    have hri := (mem_filter.mp hi).2
    rw [hrev hri, Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hri]

/-- Multiplier of the alternating sum at height ⌊n/d⌋. Each new term
cancels the contribution from proper divisors of d. -/
noncomputable def removalWeight (d : ℕ) : ℝ :=
  if 1 < d then
    -∑ r ∈ (Ioc 0 (d-1)).attach, removalWeight r.val * dilatedSign r.val d
  else 1
termination_by d
decreasing_by
  have := mem_Ioc.mp r.property
  omega

private theorem removalWeight_eq {d : ℕ} (hd : 1 < d) :
    removalWeight d = -∑ r ∈ Ioc 0 (d-1), removalWeight r * dilatedSign r d := by
  rw [removalWeight, ite_eq_left hd]
  exact congrArg Neg.neg (sum_attach (Ioc 0 (d-1)) (fun r => removalWeight r * dilatedSign r d))

private theorem removalWeight_one : removalWeight 1 = 1 := by
  rw [removalWeight, ite_eq_right (by decide : ¬1 < 1)]

private theorem removed {k d : ℕ} (hd : 0 < d) (hk : d ≤ k) :
    ∑ r ∈ Ioc 0 k, removalWeight r * dilatedSign r d = if d = 1 then 1 else 0 := by
  rw [← sum_Ioc_consecutive _ (Nat.zero_le d) hk, sum_eq_zero (s := Ioc d k) (by
    intro r hr
    rw [dilatedSign_zero hd (mem_Ioc.mp hr).1, mul_zero]), add_zero]
  have he : Ioc 0 d = Ioc 0 ((d-1)+1) := by rw [Nat.sub_add_cancel hd]
  rw [he, sum_Ioc_succ_top (Nat.zero_le _), Nat.sub_add_cancel hd, dilatedSign_self hd, mul_one]
  by_cases h : d = 1
  · simp [h, removalWeight_one]
  rw [ite_eq_right h, removalWeight_eq (by omega : 1 < d), add_neg_cancel]

private theorem proper_weights {k d : ℕ} (hd : 1 < d) (hk : d ≤ k) :
    |removalWeight d| ≤ ∑ q ∈ Ioc 1 k with q ∣ d, |removalWeight (d/q)| := by
  rw [removalWeight_eq hd, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ Ioc 0 (d-1) with r ∣ d, |removalWeight r| := by
      rw [sum_filter]
      refine sum_le_sum fun r _ => ?_
      simp only [dilatedSign, abs_mul]
      split_ifs <;> simp [abs_pow]
    _ ≤ _ := by
      have hzero : d ≠ 0 := by omega
      apply sum_le_sum_of_injOn (fun r => d/r)
      · intro r hr s hs he
        have hr' := (mem_filter.mp hr).2
        have hs' := (mem_filter.mp hs).2
        exact (Nat.div_div_self hr' hzero).symm.trans
          ((congrArg (d / ·) he).trans (Nat.div_div_self hs' hzero))
      · intro q hq
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
        obtain ⟨hr,hrd⟩ := mem_filter.mp hr
        obtain ⟨hp,hl⟩ := mem_Ioc.mp hr
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, (Nat.div_le_self d r).trans hk⟩,
          Nat.div_dvd_of_dvd hrd⟩
        apply Nat.lt_of_mul_lt_mul_left (a := r)
        rw [Nat.mul_div_cancel' hrd, mul_one]
        omega
      · intro r hr
        rw [Nat.div_div_self (mem_filter.mp hr).2 hzero]
      · exact fun q _ _ => abs_nonneg _

noncomputable def totalCost (k : ℕ) : ℝ := ∑ r ∈ Ioc 0 k, |removalWeight r|

private theorem sum_multiples {k q : ℕ} (hq : 1 < q) :
    ∑ d ∈ Ioc 1 k with q ∣ d, |removalWeight (d/q)| = totalCost (k/q) := by
  have hp : 0 < q := by omega
  unfold totalCost
  refine sum_bij' (fun d _ => d/q) (fun r _ => r*q) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd,hqd⟩ := mem_filter.mp hd
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hd
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hqd) hp, Nat.div_le_div_right h₂⟩
  · intro r hr
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.trans_le (Nat.le_mul_of_pos_left q h₁),
      (Nat.le_div_iff_mul_le hp).mp h₂⟩, dvd_mul_left _ _⟩
  · intro d hd
    exact Nat.div_mul_cancel (mem_filter.mp hd).2
  · exact fun r _ => Nat.mul_div_cancel r hp
  · exact fun _ _ => rfl

/-- Each multiplier at d > 1 costs at most the sum of the absolute weights of its
proper divisors. Group by the complementary factor q = d/r. -/
private theorem cost_rec {k : ℕ} (hk : 1 ≤ k) :
    totalCost k ≤ 1 + ∑ q ∈ Ioc 1 k, totalCost (k/q) := by
  rw [totalCost, ← sum_Ioc_consecutive _ (Nat.zero_le 1) hk,
    sum_Ioc_succ_top (le_refl 0), Ioc_self, sum_empty, zero_add, removalWeight_one, abs_one]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ d ∈ Ioc 1 k, ∑ q ∈ Ioc 1 k with q ∣ d, |removalWeight (d/q)| := by
      refine sum_le_sum fun d hd => ?_
      exact proper_weights (mem_Ioc.mp hd).1 (mem_Ioc.mp hd).2
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      rw [← sum_filter]
      exact sum_multiples (mem_Ioc.mp hq).1

/-- Compare 1/q² with the telescoping difference 1/(q-1) - 1/q. -/
private theorem squares_sum {k : ℕ} (hk : 1 ≤ k) :
    1 + ∑ q ∈ Ioc 1 k, (↑(k/q) : ℝ)^2 ≤ (k:ℝ)^2 := by
  have htel (r : ℕ) (hr : 1 ≤ r) :
      ∑ q ∈ Ioc 1 r, ((k:ℝ)^2 / ((q:ℝ)-1) - (k:ℝ)^2 / q) = (k:ℝ)^2 - (k:ℝ)^2 / r := by
    induction r, hr using Nat.le_induction with
    | base => simp
    | succ r hr ih =>
      rw [sum_Ioc_succ_top hr, ih, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      ring
  calc
    _ ≤ 1 + ∑ q ∈ Ioc 1 k, ((k:ℝ)^2 / ((q:ℝ)-1) - (k:ℝ)^2 / q) := by
      apply add_le_add le_rfl
      refine sum_le_sum fun q hq => ?_
      have h : (1:ℝ) < q := by exact_mod_cast (mem_Ioc.mp hq).1
      have hp : 0 < (q:ℝ) - 1 := by linarith
      have hqpos : 0 < (q:ℝ) := by linarith
      calc
        _ ≤ ((k:ℝ) / q)^2 := by gcongr; exact Nat.cast_div_le
        _ ≤ _ := by
          field_simp
          nlinarith
    _ ≤ _ := by
      rw [htel k hk]
      have hpos : 0 < (k:ℝ) := by exact_mod_cast hk
      have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
      rw [sq, mul_div_cancel_right₀ _ hpos.ne']
      linarith

theorem totalCost_le (k : ℕ) (hk : 1 ≤ k) : totalCost k ≤ (k:ℝ)^2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    refine (cost_rec hk).trans (le_trans ?_ (squares_sum hk))
    apply add_le_add le_rfl
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hp,hl⟩ := mem_Ioc.mp hq
    exact ih _ (Nat.div_lt_self hk hp) (Nat.div_pos hl (by omega))

/-- The remaining coefficient at denominator d after eliminating 2 through k. -/
noncomputable def depthWeight (k d : ℕ) : ℝ :=
  ∑ r ∈ Ioc 0 k, removalWeight r * dilatedSign r d

/-- A single constant works for all depths with at most a quadratic cost. -/
theorem depthWeight_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
      depthWeight k 1 = 1 ∧ (∀ d, 2 ≤ d → d ≤ k → depthWeight k d = 0) ∧
      (∀ d, |depthWeight k d| ≤ (k:ℝ)^2) ∧ ∀ n : ℕ,
      |∑ i ∈ range n, depthWeight k (i+1) * tilted thetaError (n/(i+1))| ≤
        (k:ℝ)^2 * C * (√(n:ℝ) + 1) := by
  obtain ⟨C, hC, h⟩ := first_theta_cancellation
  unfold depthWeight
  refine ⟨C, hC, fun k hk => ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa using removed (by decide : 0 < 1) hk
  · intro d hd hdk
    simpa [show d ≠ 1 by omega] using removed (by omega : 0 < d) hdk
  · intro d
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (totalCost_le k hk))
    unfold totalCost
    refine sum_le_sum fun r _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (dilatedSign_le _ _)
  · intro n
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ r ∈ Ioc 0 k, |removalWeight r| * (C * (√(n:ℝ) + 1)) := by
        refine sum_le_sum fun r hr => ?_
        rw [← mul_sum, alt_at_multiple _ _ _ (mem_Ioc.mp hr).1, abs_mul]
        refine mul_le_mul_of_nonneg_left ((h _).2.trans ?_) (abs_nonneg _)
        gcongr
        exact Nat.div_le_self _ _
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (totalCost_le k hk) (by positivity)

/-- Choose all coefficients before the height n is given. -/
theorem overlap_depth_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∃ b : ℕ → ℝ,
      b 1 = 1 ∧ (∀ d, 2 ≤ d → d ≤ k → b d = 0) ∧
      (∀ d, |b d| ≤ (k:ℝ)^2) ∧ ∀ n : ℕ,
      |∑ i ∈ range n, b (i+1) * tilted thetaError (n/(i+1))| ≤
        (k:ℝ)^2 * C * (√(n:ℝ) + 1) := by
  obtain ⟨C, hC, h⟩ := depthWeight_bound
  exact ⟨C, hC, fun k hk => ⟨depthWeight k, h k hk⟩⟩

/-- The first comparison can be separated from every fixed initial segment
of the smaller comparisons at a square-root cost depending on its length. -/
theorem overlap_depth (k : ℕ) (hk : 1 ≤ k) :
    ∃ b : ℕ → ℝ, b 1 = 1 ∧ (∀ d, 2 ≤ d → d ≤ k → b d = 0) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        |∑ i ∈ range n, b (i+1) * tilted thetaError (n/(i+1))| ≤ C * (√(n:ℝ) + 1) := by
  obtain ⟨C, hC, h⟩ := overlap_depth_bound
  obtain ⟨b, h₁, hb, _, hsum⟩ := h k hk
  exact ⟨b, h₁, hb, (k:ℝ)^2 * C, by positivity, hsum⟩

end PrimeGeometry.Layers
