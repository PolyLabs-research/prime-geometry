module

public import FoldCost
public import FoldSieve

/-!
# Odd prime-power rows and odd columns together

All changes to the centred prefix are at odd column indices.
Only odd rows beyond the current level remain. The comparison
still requires signed cancellation at every sufficiently large height.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Filter

noncomputable def foldTestPair (f : ℕ → ℕ → ℝ) (m e : ℕ) : ℝ :=
  2 * f m (m^2/nestDenom m e) - f m (m^2/(15*overlapLevel m*e))

def FoldTestBound (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ d e, FrontPair (shiftDepth m (15*overlapLevel m)) d e →
      |foldTestPair f m e| ≤ C * (m * √(log (m:ℝ)))

def FoldControl (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n → n ≤ m^2 →
    |directTail n (directCut m) - f m n| ≤ 30000 * (m * √(log (m:ℝ)))

private theorem fold_sizes (m : ℕ) (hm : 1024 ≤ log (m:ℝ)) :
    1 ≤ directCut m ∧ 6*(directCut m*2+1) ≤ m ∧
    ((directCut m:ℝ)+1) * log (m:ℝ) ≤ 3 * (m * √(log (m:ℝ))) := by
  have hp : 0 < log (m:ℝ) := by linarith
  have hl := log_le_self (Nat.cast_nonneg (α := ℝ) m)
  have hmp : (0:ℝ) < m := hp.trans_le hl
  have hs : 32 ≤ √(log (m:ℝ)) := by
    nlinarith only [sq_sqrt hp.le,hm,sqrt_nonneg (log (m:ℝ))]
  have ht : √(log (m:ℝ)) ≤ m := by nlinarith only [hs,hl,sq_sqrt hp.le]
  have hc : (directCut m:ℝ) < m / √(log (m:ℝ)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h₀ := (lt_div_iff₀ (by positivity : 0 < √(log (m:ℝ)))).mp
    (show (directCut m:ℝ) - 1 < m / √(log (m:ℝ)) by linarith)
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · have hr : (m:ℝ) / √(log (m:ℝ)) ≤ m/32 :=
      div_le_div_of_nonneg_left hmp.le (by norm_num) hs
    have hu : 6*((directCut m:ℝ)*2+1) ≤ m := by linarith
    exact_mod_cast hu
  · have h₁ : ((directCut m:ℝ)+1)*√(log (m:ℝ)) ≤ 3*m := by linarith
    simpa only [mul_assoc,mul_self_sqrt hp.le] using
      mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg (log (m:ℝ)))

theorem fold_endpoint (m n : ℕ) (hm : 1024 ≤ log (m:ℝ)) (hn : m ≤ n) (hu : n ≤ m^2) :
    |directTail n (directCut m) - foldOdd n (directCut m) (overlapLevel m)| ≤
      30000 * (m * √(log (m:ℝ))) := by
  obtain ⟨hd,hb,hcost⟩ := fold_sizes m hm
  have hp : 0 < log (m:ℝ) := by linarith
  have hmp : (0:ℝ) < m := hp.trans_le (log_le_self (Nat.cast_nonneg _))
  have hnp := hmp.trans_le (Nat.cast_le.mpr hn)
  have hl := log_le_log hnp (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,log_pow] at hl
  have hh : (overlapLevel m:ℝ) ≤ log (m:ℝ)+1 := by
    rw [overlapLevel,Nat.cast_add_one]
    exact add_le_add_left (Nat.floor_le hp.le) _
  push_cast at hl
  refine (fold_odd_cost n (directCut m) (overlapLevel m) hd (hb.trans hn)).trans ?_
  have ha : 4000 + 1986 * log (n:ℝ) + 5916 * overlapLevel m ≤ 10000 * log (m:ℝ) := by
    linarith
  linarith only [hcost,mul_le_mul_of_nonneg_left ha
    (show 0 ≤ (directCut m:ℝ)+1 by positivity),
    show 0 ≤ (m:ℝ) * √(log (m:ℝ)) by positivity]

theorem fold_test_cost (f : ℕ → ℕ → ℝ) (hc : FoldControl f) :
    ∀ᶠ m : ℕ in atTop, ∀ d e, FrontPair (shiftDepth m (15*overlapLevel m)) d e →
      |directReading m e - foldTestPair f m e| ≤ 90000 * (m * √(log (m:ℝ))) := by
  obtain ⟨d,e,h⟩ := nest_at_height
  filter_upwards [h,hc] with m hs hm
  intro i j hij
  obtain ⟨hf,_,_,hb,hbs,ha,_⟩ := hs
  obtain ⟨rfl,rfl⟩ := frontPair_unique hf hij
  have hp (a : ℕ) (hp : 2 ≤ a) (hu : a ≤ m) :
      |directTail (m^2/a) (directCut m) - f m (m^2/a)| ≤
        30000 * (m * √(log (m:ℝ))) := by
    refine hm _ ((Nat.le_div_iff_mul_le (by omega)).mpr ?_) (Nat.div_le_self _ _)
    rw [sq]
    exact Nat.mul_le_mul_left _ hu
  have h₁ := hp _ hb (hbs.trans ha)
  have h₂ := hp _ (hb.trans hbs) ha
  unfold directReading directPair foldTestPair
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem fold_test_iff (f : ℕ → ℕ → ℝ) (hc : FoldControl f) : FoldTestBound f ↔ DirectTailBound := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨90000+C,by positivity,?_⟩
    filter_upwards [fold_test_cost f hc,h] with m h₀ h₁
    intro d e hf
    have ht := abs_sub_abs_le_abs_sub (directReading m e) (foldTestPair f m e)
    linarith only [h₀ d e hf,h₁ d e hf,ht]
  · rintro ⟨C,hC,h⟩
    refine ⟨90000+C,by positivity,?_⟩
    filter_upwards [fold_test_cost f hc,h] with m h₀ h₁
    intro d e hf
    have ht := abs_sub_abs_le_abs_sub (foldTestPair f m e) (directReading m e)
    rw [abs_sub_comm (foldTestPair f m e) (directReading m e)] at ht
    linarith only [h₀ d e hf,h₁ d e hf,ht]

noncomputable def foldReading (m e : ℕ) : ℝ :=
  2 * foldOdd (m^2/nestDenom m e) (directCut m) (overlapLevel m) -
    foldOdd (m^2/(15*overlapLevel m*e)) (directCut m) (overlapLevel m)

def OddAxesBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ d e, FrontPair (shiftDepth m (15*overlapLevel m)) d e →
      |foldReading m e| ≤ C * (m * √(log (m:ℝ)))

theorem fold_odd_iff : OddAxesBound ↔ DirectTailBound := by
  apply fold_test_iff (fun m n => foldOdd n (directCut m) (overlapLevel m))
  have hl : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop 1024)] with m hm
  exact fun n hn hu => fold_endpoint m n hm hn hu

theorem fold_odd_iff_RH : OddAxesBound ↔ RiemannHypothesis :=
  fold_odd_iff.trans direct_iff_RH

/-- The exclusions and the new cutoff can both depend on the height. -/
theorem fold_sieved_iff_RH (s : ℕ → Finset ℕ) (u : ℕ → ℕ)
    (hs : ∀ᶠ m : ℕ in atTop, 1 ≤ u m ∧ (∀ p ∈ s m, 1 < p) ∧
      2^(s m).card * (foldIndices (u m) (s m)).card ≤ directCut m) :
    FoldTestBound (fun m n => foldSieve n (u m) (s m)) ↔ RiemannHypothesis := by
  refine Iff.trans (fold_test_iff _ ?_) direct_iff_RH
  have hl : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop 1024),hs] with m hm h
  intro n hn hu
  obtain ⟨hd,_,hc⟩ := fold_sizes m hm
  obtain ⟨hi,hp,hk⟩ := h
  have hmp : (0:ℝ) < m := by linarith [log_le_self (Nat.cast_nonneg (α := ℝ) m)]
  have hnp := hmp.trans_le (Nat.cast_le.mpr hn)
  have h₀ : 1 ≤ n := Nat.cast_pos (α := ℝ) |>.mp hnp
  have h₁ := direct_block_cost n (directCut m) h₀ hd
  have hk' : (2:ℝ)^(s m).card * (foldIndices (u m) (s m)).card ≤ directCut m := by
    exact_mod_cast hk
  have h₂ := (fold_sieve_sparse n (u m) (s m) h₀ hi hp).trans
    (mul_le_mul_of_nonneg_right hk' (by have := log_natCast_nonneg n; positivity))
  have hlog := log_le_log hnp (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,log_pow] at hlog
  push_cast at hlog
  have ha := mul_le_mul_of_nonneg_left (show 1 + log (n:ℝ) ≤ 3 * log (m:ℝ) by linarith)
    (Nat.cast_nonneg (α := ℝ) (directCut m))
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,hc,ha,hm,
    show 0 ≤ (m:ℝ) * √(log (m:ℝ)) by positivity]

end PrimeGeometry.Layers
