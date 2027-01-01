module

public import ReversalCount

/-!
# Counts above the square root

Each hit at quotient t can be charged to u consecutive quotient bands
ending at t. Different hits use disjoint blocks. The continuous band
width m²/(t(t+1)) decreases with t and is at least one for t < m.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private noncomputable def edge (m t : ℕ) : ℝ := (m:ℝ)^2 / t

private theorem wide_length (m t k : ℕ) (hk : 1 ≤ k) (hkt : k ≤ t) (ht : t < m) :
    bandDiff (fun i => (i:ℝ)) (m^2) t ≤ 2 * (edge m k - edge m (k+1)) := by
  have ht' := hk.trans hkt
  have he (j : ℕ) (hj : 1 ≤ j) :
      edge m j - edge m (j+1) = (m:ℝ)^2 / (j*((j:ℝ)+1)) := by
    unfold edge
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hm : (t:ℝ)+1 ≤ m := by exact_mod_cast ht
  have h₁ : 1 ≤ edge m t - edge m (t+1) := by
    rw [he t ht', le_div_iff₀ (by positivity), one_mul, sq]
    exact mul_le_mul (by linarith only [hm]) hm (by positivity) (by positivity)
  have h₂ : edge m t - edge m (t+1) ≤ edge m k - edge m (k+1) := by
    rw [he t ht', he k hk]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
  have h₃ : ((m^2/t : ℕ) : ℝ) ≤ edge m t := by
    rw [edge, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (m^2) t
  have h₄ : edge m (t+1) ≤ ((m^2/(t+1) : ℕ) : ℝ) + 1 := by
    rw [edge, div_le_iff₀ (by positivity)]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).mp (Nat.lt_succ_self _)).le
  unfold bandDiff
  linarith only [h₁,h₂,h₃,h₄]

private theorem wide_card (m u x b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m) :
    (((Ioc m (m^2/b)).filter (fun j => u ∣ m^2/j + x)).card : ℝ) =
      ∑ t ∈ (Ico b m).filter (fun t => u ∣ t+x), bandDiff (fun i => (i:ℝ)) (m^2) t := by
  have hm := hb.trans hbm
  have h := rows_to_bands (fun t => if u ∣ t+x then 1 else 0) (fun i => (i:ℝ))
    (m^2) b m hb hbm
  rw [show m^2/m = m by rw [sq,Nat.mul_div_cancel _ hm]] at h
  rw [← sum_boole, sum_filter]
  simp only [ite_mul, zero_mul, one_mul] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun j hj => ?_
  have hj' : 1 ≤ j := by have := (mem_Ioc.mp hj).1; omega
  rw [Nat.cast_sub hj', Nat.cast_one, sub_sub_cancel]

private theorem wide_telescope (m u b : ℕ) (hu : 1 ≤ u) (hb : 2*u ≤ b)
    (hbm : b ≤ m) :
    (∑ k ∈ Ico (b+1-u) m, (edge m k - edge m (k+1))) ≤ 2*((m^2/b : ℕ) : ℝ) := by
  have hs : b+1-u ≤ m := by omega
  have he : (∑ k ∈ Ico (b+1-u) m, (edge m k - edge m (k+1))) =
      edge m (b+1-u) - edge m m := by
    simpa only [neg_sub_neg] using sum_Ico_sub (fun k => -edge m k) hs
  have hm : 2 ≤ m := by omega
  have h₁ : edge m (b+1-u) ≤ 2 * edge m b := by
    have hh : (b:ℝ) ≤ 2 * (↑(b+1-u):ℝ) := by exact_mod_cast (by omega : b ≤ 2 * (b+1-u))
    have hp : 1 ≤ b+1-u := by omega
    have hb' : 1 ≤ b := by omega
    rw [edge, edge, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (m:ℝ))]
  have h₂ : edge m b ≤ ((m^2/b : ℕ) : ℝ) + 1 := by
    have hb' : 1 ≤ b := by omega
    rw [edge, div_le_iff₀ (by positivity)]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hb').mp (Nat.lt_succ_self _)).le
  have h₃ : edge m m = (m:ℝ) := by
    rw [edge, div_eq_iff (by positivity), sq]
  have h₄ : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [he]
  linarith only [h₁,h₂,h₃,h₄]

/-- In the interval above m each translated residue of the quotient
has at most four times its proportional share of the rows through m²/b. -/
theorem quotientHits_wide (m u x b : ℕ) (hu : 1 ≤ u) (hb : 2*u ≤ b) (hbm : b ≤ m) :
    u * ((Ioc m (m^2/b)).filter (fun j => u ∣ m^2/j + x)).card ≤ 4 * (m^2/b) := by
  let S := (Ico b m).filter (fun t => u ∣ t+x)
  let block := fun t : ℕ => Ico (t+1-u) (t+1)
  have ht (t : ℕ) (h : t ∈ S) : (b ≤ t ∧ t < m) ∧ u ∣ t+x := by
    simpa only [S, mem_filter, mem_Ico] using h
  have hs : (S : Set ℕ).PairwiseDisjoint block := by
    intro t ht₁ s hs₁ hts
    apply disjoint_left.mpr
    intro k hkt hks
    obtain ⟨ha,hb'⟩ := mem_Ico.mp hkt
    obtain ⟨hc,hd⟩ := mem_Ico.mp hks
    rcases lt_or_gt_of_ne hts with h | h
    · have := Nat.le_of_dvd (show 0 < s+x - (t+x) by omega)
        (Nat.dvd_sub (ht s hs₁).2 (ht t ht₁).2)
      omega
    · have := Nat.le_of_dvd (show 0 < t+x - (s+x) by omega)
        (Nat.dvd_sub (ht t ht₁).2 (ht s hs₁).2)
      omega
  have hsub : S.biUnion block ⊆ Ico (b+1-u) m := by
    intro k hk
    obtain ⟨t,ht',hkt⟩ := mem_biUnion.mp hk
    obtain ⟨h₁,h₂⟩ := (ht t ht').1
    obtain ⟨h₃,h₄⟩ := mem_Ico.mp hkt
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hsum : (u:ℝ) * ∑ t ∈ S, bandDiff (fun i => (i:ℝ)) (m^2) t ≤
      2 * ∑ k ∈ S.biUnion block, (edge m k - edge m (k+1)) := by
    rw [sum_biUnion hs, mul_sum, mul_sum]
    refine sum_le_sum fun t ht' => ?_
    obtain ⟨h₁,h₂⟩ := (ht t ht').1
    have hcard : (block t).card = u := by rw [Nat.card_Ico]; omega
    rw [mul_sum, ← hcard]
    simp only [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨h₃,h₄⟩ := mem_Ico.mp hk
    exact wide_length m t k (by omega) (by omega) h₂
  have hwidth : (∑ k ∈ S.biUnion block, (edge m k - edge m (k+1))) ≤
      2 * ((m^2/b : ℕ) : ℝ) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) (wide_telescope m u b hu hb hbm)
    intro k hk _
    have hk' := (mem_Ico.mp hk).1
    have hp : 1 ≤ k := by omega
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.le_succ k))
  have hresult : (u:ℝ) * ((Ioc m (m^2/b)).filter (fun j => u ∣ m^2/j + x)).card ≤
      4 * ((m^2/b : ℕ) : ℝ) := by
    rw [wide_card m u x b (by omega) hbm]
    linarith only [hsum, hwidth]
  exact_mod_cast hresult

end PrimeGeometry.Layers
