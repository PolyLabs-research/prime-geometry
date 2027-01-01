module

public import ShiftRows
public import ShiftFirst
public import ShiftLevel

/-!
# Overlap alone cannot pay for the shifted groups

Combine all copies with the same row before taking its absolute
value. The first surviving dilation has an entire quotient band
to itself. At arbitrarily large dyadic levels, that band alone
exceeds any fixed multiple of m log² m.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Finset

/-- Cost after combining copies of the same row but before allowing
different rows to cancel each other. -/
noncomputable def shiftedAbsoluteRows (m a r : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 (m^2), |shiftWeight m a r (m^2/j) * (thetaError j - thetaError (j-1))|

/-- A later dilation has quotient strictly below a on this band. -/
theorem shiftWeight_front (m a r d : ℕ) (ha : 1 ≤ a) (hr : r < d) (hd : d ≤ m^2)
    (h : ∀ i : ℕ, r < i → i < d → depthWeight r i = 0) :
    shiftWeight m a r (a*d) = -(depthWeight r d * bandWeight m a) := by
  unfold shiftWeight
  rw [sum_eq_single_of_mem d (mem_Ioc.mpr ⟨hr,hd⟩)]
  · rw [Nat.mul_div_cancel _ (by omega : 0 < d), ite_eq_left (mem_Ico.mpr ⟨le_rfl, by omega⟩)]
  · intro i hi hne
    rcases lt_or_gt_of_ne hne with hl|hg
    · rw [h i (mem_Ioc.mp hi).1 hl, zero_mul]
    · have ht : a*d/i < a := (Nat.div_lt_iff_lt_mul (by omega : 0 < i)).mpr
        (Nat.mul_lt_mul_of_pos_left hg ha)
      rw [ite_eq_right (fun h' => ht.not_ge (mem_Ico.mp h').1), mul_zero]

/-- One band with a combined coefficient of magnitude at least one
forces an absolute cost of at least m²/(4t²). -/
theorem shiftedAbsoluteRows_lower (m a r t : ℕ) (ht : 1 ≤ t) (hm : 8 ≤ m) (h : 2*t ≤ m)
    (hw : 1 ≤ |shiftWeight m a r t|) :
    (m:ℝ)^2 ≤ 4 * (t:ℝ)^2 * shiftedAbsoluteRows m a r := by
  refine (bandLength_lower m t ht h).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hb : m ≤ m^2/(t+1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), sq]
    exact Nat.mul_le_mul_left m (by omega)
  have hu : m^2/(t+1) ≤ m^2/t := Nat.div_le_div_left (Nat.le_succ _) ht
  calc
    _ = ∑ _j ∈ Ioc (m^2/(t+1)) (m^2/t), (1:ℝ) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hu, mul_one, bandLength, bandDiff]
    _ ≤ ∑ j ∈ Ioc (m^2/(t+1)) (m^2/t),
        |shiftWeight m a r (m^2/j) * (thetaError j - thetaError (j-1))| := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hj
      have he : m^2/j = t := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le ht).mp hr
        · rw [Nat.mul_comm]
          exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).mp hl
      rw [he, abs_mul]
      exact one_le_mul_of_one_le_of_one_le hw (theta_step_lower j (by omega))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc (Nat.zero_le _) (Nat.div_le_self _ _)) (fun _ _ _ => abs_nonneg _)

private theorem shifted_large_band (m q : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (hm : 8 ≤ m) (hq : q ≤ 250 * (overlapLevel m)^3)
    (h : 250000*C*(overlapLevel m:ℝ)^8 < m) :
    4 * (q:ℝ)^2 * (C * (m * log (m:ℝ)^2)) < (m:ℝ)^2 := by
  have hlm : log (m:ℝ) ≤ (overlapLevel m:ℝ) := by
    simpa [overlapLevel] using (Nat.lt_floor_add_one (log (m:ℝ))).le
  have hq' : (q:ℝ) ≤ 250 * (overlapLevel m:ℝ)^3 := by exact_mod_cast hq
  have hp : 0 < (m:ℝ) := by positivity
  have := log_natCast_nonneg m
  calc
    _ ≤ 4 * (250 * (overlapLevel m:ℝ)^3)^2 * (C * (m * (overlapLevel m:ℝ)^2)) := by gcongr
    _ = 250000*C*(overlapLevel m:ℝ)^8 * m := by ring
    _ < _ := by rw [sq]; exact mul_lt_mul_of_pos_right h hp

/-- At arbitrarily large heights the first group is retained and
shifted, yet its combined row weights cannot be charged separately
on the target scale. -/
theorem shiftedAbsoluteRows_obstruction (C : ℝ) (hc : 0 ≤ C) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ 8 ≤ m ∧ 2 * (15 * overlapLevel m) ≤ m ∧
      15 * overlapLevel m < shiftLimit m ∧
      ((15 * overlapLevel m:ℕ):ℝ) * (overlapCut m:ℝ)^2 < (m:ℝ) * totalCost (overlapCut m) ∧
      C * (m * log (m:ℝ)^2) <
        shiftedAbsoluteRows m (15 * overlapLevel m) (shiftDepth m (15 * overlapLevel m)) := by
  obtain ⟨m,t,ht,hm⟩ := large_shift_level (1000000 + 250000*C + N)
  have hl : 1 ≤ overlapLevel m := Nat.succ_pos _
  have hl' : (1:ℝ) ≤ overlapLevel m := by exact_mod_cast hl
  have hn := Nat.cast_nonneg (α := ℝ) N
  have hd : 1000000 * (overlapLevel m)^8 < m := by
    have h : 1000000 * (overlapLevel m:ℝ)^8 < m :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hm
    exact_mod_cast h
  have hN : (N:ℝ) ≤ m := by
    refine le_trans ?_ hm.le
    exact (le_mul_of_one_le_right hn (one_le_pow₀ hl' (n := 8))).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨h8,h2,he,hr⟩ := shift_retained m hd
  refine ⟨m, by exact_mod_cast hN, h8, h2, he, hr, ?_⟩
  let a := 15 * overlapLevel m
  let r := shiftDepth m a
  have ha : 1 ≤ a := by unfold a; omega
  have hR : 1 ≤ r := Nat.div_pos he.le ha
  obtain ⟨d,hd₁,hd₂,hd₃,hzero⟩ := depthWeight_first r hR
  have hq : a*d ≤ 250 * (overlapLevel m)^3 := by
    calc
      _ ≤ a * (2*r) := Nat.mul_le_mul_left _ hd₂
      _ = 2 * (a*r) := by ring
      _ ≤ 2 * (overlapCut m)^3 :=
        Nat.mul_le_mul_left _ ((Nat.mul_div_le _ _).trans (min_le_left _ _))
      _ ≤ 2 * (5 * overlapLevel m)^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      _ = _ := by ring
  have hpow := pow_le_pow_right₀ hl (by decide : 3 ≤ 8)
  have hm' : 2 * (a*d) ≤ m := by omega
  have hd' : d ≤ m^2 := by
    have h := Nat.le_mul_of_pos_left d ha
    have h' : m^1 ≤ m^2 := pow_le_pow_right₀ (by omega) (by decide : 1 ≤ 2)
    rw [pow_one] at h'
    omega
  have hw : 1 ≤ |shiftWeight m a r (a*d)| := by
    rw [shiftWeight_front m a r d ha hd₁ hd' hzero, abs_neg, abs_mul]
    apply one_le_mul_of_one_le_of_one_le hd₃
    unfold a
    rw [first_dyadic_weight m t ht, abs_neg, abs_of_pos (by positivity : 0 < (2:ℝ)^t)]
    exact one_le_pow₀ (by norm_num)
  have hcost : 250000*C*(overlapLevel m:ℝ)^8 < m :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hm
  have hpos : 1 ≤ a*d := Nat.mul_pos ha (by omega)
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 4 * (↑(a*d):ℝ)^2 by positivity)
  exact (shifted_large_band m _ C hc h8 hq hcost).trans_le
    (shiftedAbsoluteRows_lower m a r _ hpos h8 hm' hw)

end PrimeGeometry.Layers
