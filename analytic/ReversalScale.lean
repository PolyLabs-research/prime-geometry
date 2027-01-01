module

public import ReversalMass

/-!
# Absorbing the factors in the single-step estimate

The largest width is at most twice the cubic cutoff. Its fifth power
eventually fits below m. The two harmonic factors and the logarithm
of the width together cost at most five powers of 1 + log k. This
leaves room for a factor √k on the target scale.
-/

public section

namespace PrimeGeometry.Layers

open Real Filter

private theorem reversal_width_eventually :
    ∀ᶠ m : ℕ in atTop, (2*(overlapCut m)^3)^5 ≤ m := by
  have hl : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    hl.eventually (eventually_ge_atTop ((Nat.factorial 16 : ℝ) * (2:ℝ)^5 * (15:ℝ)^15))] with m hm hlog
  have h := log_natCast_nonneg m
  have he := pow_div_factorial_le_exp _ h 16
  rw [exp_log (by positivity)] at he
  norm_num [Nat.factorial] at he hlog
  have hk : (2*(overlapCut m:ℝ)^3)^5 ≤ m := by
    calc
      _ ≤ (2*(15*log (m:ℝ))^3)^5 := by
        have := overlapCut_bound m hm
        gcongr
      _ ≤ _ := by linarith only [he, mul_le_mul_of_nonneg_right hlog (pow_nonneg h 15)]
  exact_mod_cast hk

private theorem reversal_harmonic (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (h : r ≤ k^3) :
    12 * removalHarm k * removalHarm r + 2 ≤ 974 * (1 + log (k:ℝ))^4 := by
  have hrk : (r:ℝ) ≤ (k:ℝ)^3 := by exact_mod_cast h
  have hlog : 1 + log (r:ℝ) ≤ 3 * (1 + log (k:ℝ)) :=
    (add_le_add_right (log_le_log (by positivity) hrk) 1).trans (shift_logs k hk)
  have hv : 1 ≤ 1 + log (k:ℝ) := le_add_of_nonneg_right (log_natCast_nonneg k)
  have hu := log_natCast_nonneg r
  have hn := removalHarm_nonneg r
  calc
    _ ≤ 12 * (3*(1+log (k:ℝ))^2) * (3*(3*(1+log (k:ℝ)))^2) + 2 := by
      have hk' := removalHarm_log k hk
      have hr' := (removalHarm_log r hr).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hlog 2) (by norm_num : (0:ℝ) ≤ 3))
      gcongr
    _ ≤ _ := by linarith only [one_le_pow₀ hv (n := 4)]

private theorem reversal_fifth {C : ℝ}
    (h : ∀ k : ℕ, 1 ≤ k → √((k:ℝ)^3) * (1 + log (k:ℝ))^6 ≤ C * (k:ℝ)^2)
    (k : ℕ) (hk : 1 ≤ k) :
    (1 + log (k:ℝ))^5 * √(k:ℝ) ≤ C * (k:ℝ) := by
  have hs : √((k:ℝ)^3) = k * √(k:ℝ) := by
    rw [pow_succ, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hv : 1 ≤ 1 + log (k:ℝ) := le_add_of_nonneg_right (log_natCast_nonneg k)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k)
  calc
    _ = √((k:ℝ)^3) * (1 + log (k:ℝ))^5 := by rw [hs]; ring
    _ ≤ √((k:ℝ)^3) * (1 + log (k:ℝ))^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv (by decide : 5 ≤ 6)) (by positivity)
    _ ≤ C * (k:ℝ)^2 := h k hk
    _ = _ := by ring

/-- The cost of the first m rows in one jump is smaller than the
target scale by at least a square root of the cutoff, up to a constant. -/
theorem reversal_scale :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      let k := overlapCut m
      let a := 15 * overlapLevel m
      let r := shiftDepth m a
      (2*a*r)^5 ≤ m ∧
        ((12 * removalHarm k * removalHarm r + 2) *
          (21 * (m:ℝ) * (1 + log (↑(2*a*r) : ℝ)) * (1 + log (m:ℝ)))) * √(k:ℝ) ≤
            C * (m * log (m:ℝ)^2) := by
  obtain ⟨D,hD,h⟩ := shift_scale
  refine ⟨974*21*4*2*15*D, by positivity, ?_⟩
  have hl : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hl.eventually (eventually_ge_atTop 1),
    reversal_width_eventually, front_eventually] with m hm hlog hw hf
  let k := overlapCut m
  let a := 15 * overlapLevel m
  let r := shiftDepth m a
  have hk : 2 ≤ k := by unfold k overlapCut overlapLevel; omega
  have ha : 1 ≤ a := by unfold a overlapLevel; omega
  have hr : 1 ≤ r := Nat.div_pos hf.1.le ha
  have har : a*r ≤ k^3 := (Nat.mul_div_le (shiftLimit m) a).trans (min_le_left _ _)
  have hx : 2*a*r ≤ 2*k^3 := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ har
  refine ⟨(Nat.pow_le_pow_left hx 5).trans hw,?_⟩
  have hk' : 1 ≤ k := by omega
  have hr' := (Nat.le_mul_of_pos_left r ha).trans har
  have hv : (↑(2*a*r):ℝ) ≤ (k:ℝ)^4 := by
    exact_mod_cast hx.trans (show 2*k^3 ≤ k^4 by
      rw [pow_succ k 3, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hk)
  have h₁ : 1 + log (↑(2*a*r):ℝ) ≤ 4*(1 + log (k:ℝ)) := by
    have hu := log_le_log (by positivity) hv
    rw [log_pow] at hu
    norm_num at hu ⊢
    linarith only [hu]
  have h₂ : 1 + log (m:ℝ) ≤ 2*log (m:ℝ) := by linarith only [hlog]
  have h₃ := reversal_harmonic k r hk' hr hr'
  have h₄ := (reversal_fifth h k hk').trans
    (mul_le_mul_of_nonneg_left (overlapCut_bound m hm) hD)
  have h₅ := log_natCast_nonneg (2*a*r)
  have h₆ := log_natCast_nonneg k
  have h₇ := log_natCast_nonneg m
  calc
    _ ≤ (974*(1+log (k:ℝ))^4) *
        (21 * (m:ℝ) * (4*(1+log (k:ℝ))) * (2*log (m:ℝ))) * √(k:ℝ) := by
      gcongr
    _ = (974*21*4*2*m*log (m:ℝ)) * ((1+log (k:ℝ))^5*√(k:ℝ)) := by ring
    _ ≤ (974*21*4*2*m*log (m:ℝ)) * (D*(15*log (m:ℝ))) :=
      mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = _ := by ring

end PrimeGeometry.Layers
