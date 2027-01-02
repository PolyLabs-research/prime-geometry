module

public import RowOdd

/-!
# An odd-row criterion without a separate area term

For each selected endpoint we retain only odd prime powers above the
level. The cost of removing the other indices and centring both moments
fits inside the same allowance as the original comparison.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Filter

noncomputable def rowReading (m e : ℕ) : ℝ :=
  2 * rowOdd (m^2/nestDenom m e) (directCut m) (overlapLevel m) -
    rowOdd (m^2/(15*overlapLevel m*e)) (directCut m) (overlapLevel m)

def OddRowBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ d e, FrontPair (shiftDepth m (15*overlapLevel m)) d e →
      |rowReading m e| ≤ C * (m * √(log (m:ℝ)))

private theorem row_sizes (m : ℕ) (hm : 16 ≤ log (m:ℝ)) :
    1 ≤ directCut m ∧ 2*(directCut m+1) ≤ m ∧
    ((directCut m:ℝ)+1) * log (m:ℝ) ≤ 3 * (m * √(log (m:ℝ))) := by
  have hp : 0 < log (m:ℝ) := by linarith
  have hl := log_le_self (Nat.cast_nonneg (α := ℝ) m)
  have hmp : (0:ℝ) < m := hp.trans_le hl
  have hs : 4 ≤ √(log (m:ℝ)) := by
    nlinarith only [sq_sqrt hp.le,hm,sqrt_nonneg (log (m:ℝ))]
  have ht : √(log (m:ℝ)) ≤ m := by nlinarith only [hs,hl,sq_sqrt hp.le]
  have hc : (directCut m:ℝ) < m / √(log (m:ℝ)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h₀ := (lt_div_iff₀ (by positivity : 0 < √(log (m:ℝ)))).mp
    (show (directCut m:ℝ) - 1 < m / √(log (m:ℝ)) by linarith)
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · have hr : (m:ℝ) / √(log (m:ℝ)) ≤ m/4 :=
      div_le_div_of_nonneg_left hmp.le (by norm_num) hs
    have hu : 2*((directCut m:ℝ)+1) ≤ m := by linarith
    exact_mod_cast hu
  · have h₁ : ((directCut m:ℝ)+1)*√(log (m:ℝ)) ≤ 3*m := by linarith
    simpa only [mul_assoc,mul_self_sqrt hp.le] using
      mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg (log (m:ℝ)))

theorem row_endpoint (m n : ℕ) (hm : 16 ≤ log (m:ℝ)) (hn : m ≤ n) (hu : n ≤ m^2) :
    |directTail n (directCut m) - rowOdd n (directCut m) (overlapLevel m)| ≤
      2600 * (m * √(log (m:ℝ))) := by
  obtain ⟨hd,hb,hcost⟩ := row_sizes m hm
  have hp : 0 < log (m:ℝ) := by linarith
  have hmp : (0:ℝ) < m := hp.trans_le (log_le_self (Nat.cast_nonneg _))
  have hnp := hmp.trans_le (Nat.cast_le.mpr hn)
  have hl := log_le_log hnp (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,log_pow] at hl
  have hh : (overlapLevel m:ℝ) ≤ log (m:ℝ)+1 := by
    rw [overlapLevel,Nat.cast_add_one]
    exact add_le_add_left (Nat.floor_le hp.le) _
  push_cast at hl
  refine (row_odd_cost n (directCut m) (overlapLevel m) hd (hb.trans hn)).trans ?_
  have ha : 131 + 164 * log (n:ℝ) + 198 * overlapLevel m ≤ 856 * log (m:ℝ) := by
    linarith
  linarith only [hcost,mul_le_mul_of_nonneg_left ha
    (show 0 ≤ (directCut m:ℝ)+1 by positivity),
    show 0 ≤ (m:ℝ) * √(log (m:ℝ)) by positivity]

theorem row_reading_cost :
    ∀ᶠ m : ℕ in atTop, ∀ d e, FrontPair (shiftDepth m (15*overlapLevel m)) d e →
      |directReading m e - rowReading m e| ≤ 7800 * (m * √(log (m:ℝ))) := by
  obtain ⟨d,e,h⟩ := nest_at_height
  have hl : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,hl.eventually (eventually_ge_atTop 16)] with m hs hm
  intro i j hij
  obtain ⟨hf,_,_,hb,hbs,ha,_⟩ := hs
  obtain ⟨rfl,rfl⟩ := frontPair_unique hf hij
  have hp (a : ℕ) (hp : 2 ≤ a) (hu : a ≤ m) :
      |directTail (m^2/a) (directCut m) - rowOdd (m^2/a) (directCut m) (overlapLevel m)| ≤
        2600 * (m * √(log (m:ℝ))) := by
    refine row_endpoint _ _ hm ((Nat.le_div_iff_mul_le (by omega)).mpr ?_) (Nat.div_le_self _ _)
    rw [sq]
    exact Nat.mul_le_mul_left _ hu
  have h₁ := hp _ hb (hbs.trans ha)
  have h₂ := hp _ (hb.trans hbs) ha
  unfold directReading directPair rowReading
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem row_odd_iff : OddRowBound ↔ DirectTailBound := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨7800+C,by positivity,?_⟩
    filter_upwards [row_reading_cost,h] with m h₀ h₁
    intro d e hf
    have ht := abs_sub_abs_le_abs_sub (directReading m e) (rowReading m e)
    linarith only [h₀ d e hf,h₁ d e hf,ht]
  · rintro ⟨C,hC,h⟩
    refine ⟨7800+C,by positivity,?_⟩
    filter_upwards [row_reading_cost,h] with m h₀ h₁
    intro d e hf
    have ht := abs_sub_abs_le_abs_sub (rowReading m e) (directReading m e)
    rw [abs_sub_comm (rowReading m e) (directReading m e)] at ht
    linarith only [h₀ d e hf,h₁ d e hf,ht]

theorem row_odd_iff_RH : OddRowBound ↔ RiemannHypothesis :=
  row_odd_iff.trans direct_iff_RH

end PrimeGeometry.Layers
