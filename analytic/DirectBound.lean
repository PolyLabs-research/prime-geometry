module

public import DirectQuot

/-!
# Fitting the block cost into the selected comparison's allowance

Taking the ceiling of m / √log m leaves only prime-power arguments
up to m / (√log m)^5. The cost of the removed blocks, even estimated
one by one, fits inside the RH-equivalent budget.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Filter

noncomputable def directCut (m : ℕ) := ⌈(m:ℝ) / √(log (m:ℝ))⌉₊

noncomputable def directReading (m e : ℕ) :=
  directPair (m^2/nestDenom m e) (m^2/(15*overlapLevel m*e)) (directCut m)

private theorem direct_sizes (m : ℕ) (hm : 1 ≤ log (m:ℝ)) :
    1 ≤ directCut m ∧ (directCut m:ℝ) * log (m:ℝ) ≤ 2 * m * √(log (m:ℝ)) := by
  have hpos : 0 < log (m:ℝ) := by linarith
  have ht := log_le_self (Nat.cast_nonneg (α := ℝ) m)
  have hp : 0 < (m:ℝ) := hpos.trans_le ht
  have hs := one_le_sqrt.mpr hm
  have hsr : √(log (m:ℝ)) ≤ (m:ℝ) := by
    nlinarith only [hs,ht,sq_sqrt hpos.le]
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_⟩
  have hd : (directCut m:ℝ) < m / √(log (m:ℝ)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h₁ := (lt_div_iff₀ (by positivity : 0 < √(log (m:ℝ)))).mp
    (show (directCut m:ℝ) - 1 < m / √(log (m:ℝ)) by linarith)
  have h₂ : (directCut m:ℝ)*√(log (m:ℝ)) ≤ 2*m := by linarith
  simpa only [mul_assoc,mul_self_sqrt hpos.le] using
    mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg (log (m:ℝ)))

/-- Every remaining sample in either tail is at most this large. -/
theorem direct_row_limit (m b n k : ℕ) (hm : 1 ≤ log (m:ℝ))
    (hb : log (m:ℝ)^3 ≤ b) (hn : n ≤ m^2/b) (hk : directCut m < k) :
    (↑(n/k):ℝ) * (√(log (m:ℝ)))^5 ≤ m := by
  have hp : 0 < log (m:ℝ) := by linarith
  have hm' : 0 < (m:ℝ) := hp.trans_le (log_le_self (Nat.cast_nonneg m))
  have hb' : 0 < b := Nat.cast_pos (α := ℝ) |>.mp ((pow_pos hp 3).trans_le hb)
  have hl : (m:ℝ) ≤ (k:ℝ) * √(log (m:ℝ)) :=
    (div_le_iff₀ (by positivity)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk.le))
  have h₁ : (↑(n/k):ℝ)*k*b ≤ (m:ℝ)^2 := by
    exact_mod_cast ((Nat.mul_le_mul_right b (Nat.div_mul_le_self n k)).trans
      ((Nat.le_div_iff_mul_le hb').mp hn))
  apply le_of_mul_le_mul_right _ hm'
  calc
    _ ≤ (↑(n/k):ℝ) * (√(log (m:ℝ)))^5 * (k*√(log (m:ℝ))) := by gcongr
    _ = (↑(n/k):ℝ) * k * log (m:ℝ)^3 := by
      conv => rhs; rw [← sq_sqrt hp.le]
      ring
    _ ≤ (↑(n/k):ℝ) * k * b := by gcongr
    _ ≤ _ := by rw [← sq]; exact h₁

theorem direct_selected_range :
    ∀ᶠ m : ℕ in atTop, ∀ d e, FrontPair (shiftDepth m (15*overlapLevel m)) d e →
      let y := m^2/nestDenom m e
      let v := m^2/(15*overlapLevel m*e)
      1 ≤ v ∧ v ≤ y ∧ y ≤ m^2 ∧
      ∀ n ≤ y, ∀ k > directCut m, (↑(n/k):ℝ) * (√(log (m:ℝ)))^5 ≤ m := by
  obtain ⟨d,e,h⟩ := nest_at_height
  have hl : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,hl.eventually (eventually_ge_atTop 1)] with m hm hlog
  intro u v huv
  obtain ⟨hf,_,_,hb,hbs,ha,hlo,_⟩ := hm
  obtain ⟨rfl,rfl⟩ := frontPair_unique huv hf
  refine ⟨?_,Nat.div_le_div_left hbs (by omega),Nat.div_le_self _ _,
    fun n hn k hk => direct_row_limit _ _ _ _ hlog hlo hn hk⟩
  exact Nat.div_pos (ha.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)) (by omega)

theorem direct_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ d e, FrontPair (shiftDepth m (15*overlapLevel m)) d e →
      |nestComparison m e + directReading m e| ≤ C * (m * √(log (m:ℝ))) := by
  obtain ⟨C,hC,h⟩ := direct_pair_bound
  refine ⟨20+C,by positivity,?_⟩
  have hl : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [direct_selected_range,hl.eventually (eventually_ge_atTop 1)] with m hR hm
  intro d e hde
  let y := m^2/nestDenom m e
  obtain ⟨hv,hvy,hy,_⟩ := hR d e hde
  obtain ⟨hd,hcost⟩ := direct_sizes m hm
  refine (h y _ _ hv hvy hd).trans ?_
  have hp : 0 < y := hv.trans hvy
  have hly := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hp) (Nat.cast_le.mpr hy)
  rw [Nat.cast_pow,log_pow] at hly
  push_cast at hly
  have hlog : 1 + log (y:ℝ) ≤ 3*log (m:ℝ) := by linarith
  have hs : √(y:ℝ) ≤ m := sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hy⟩
  have hm' : 1 ≤ (m:ℝ) := hm.trans (log_le_self (Nat.cast_nonneg m))
  have hms : (m:ℝ) ≤ m * √(log (m:ℝ)) := le_mul_of_one_le_right (by positivity) (one_le_sqrt.mpr hm)
  linarith only [hm',hms,hcost,mul_le_mul_of_nonneg_left (hs.trans hms) hC,
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (directCut m))]

end PrimeGeometry.Layers
