module

public import ShiftAlt
public import ShiftSupport
public import ShiftScale

/-!
# A common bound for all groups moved at one square

The shift depth depends on the start of the group. Their product
never exceeds the cubic cutoff. This controls both the square root
and the logarithms in the error bound.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real

theorem shiftLimit_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ shiftLimit m := by
  have hk : 1 ≤ overlapCut m := by unfold overlapCut overlapLevel; omega
  apply le_min (Nat.one_le_pow _ _ hk)
  exact Nat.le_sqrt.mpr (by simpa using Nat.mul_le_mul hk hm)

theorem shift_early (m a : ℕ) (h : a < shiftLimit m) :
    a^2 < overlapCut m * m := by
  have ha := lt_of_lt_of_le h (min_le_right _ _)
  exact (Nat.pow_lt_pow_left ha (by decide : 2 ≠ 0)).trans_le (Nat.sqrt_le' _)

/-- A bound depending only on the height, common to all altered groups. -/
noncomputable def shiftPrice (C : ℝ) (m : ℕ) : ℝ :=
  972 * C * m * √((overlapCut m:ℝ)^3) * (1 + log (overlapCut m:ℝ))^4

theorem shiftPrice_nonneg {C : ℝ} (h : 0 ≤ C) (m : ℕ) : 0 ≤ shiftPrice C m := by
  unfold shiftPrice
  positivity

theorem shiftedBand_uniform {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n : ℕ, |alt n thetaError| ≤ C * √(n:ℝ))
    (m a : ℕ) (hm : 1 ≤ m) (ha : 1 ≤ a) (hs : a < shiftLimit m) :
    |bandTotal m a (2*a) thetaError - shiftedBand m a (shiftDepth m a) thetaError| ≤
      shiftPrice C m := by
  let k := overlapCut m
  let r := shiftDepth m a
  have hk : 1 ≤ k := by unfold k overlapCut overlapLevel; omega
  have hr : 1 ≤ r := Nat.div_pos hs.le ha
  have hprod : a * r ≤ k^3 :=
    (Nat.mul_div_le _ _).trans (min_le_left _ _)
  have hprod' : (a:ℝ)*r ≤ (k:ℝ)^3 := by exact_mod_cast hprod
  have hrk : (r:ℝ) ≤ (k:ℝ)^3 := by
    exact_mod_cast (Nat.le_mul_of_pos_left r ha).trans hprod
  have hlog : 1 + log (r:ℝ) ≤ 3 * (1 + log (k:ℝ)) :=
    (add_le_add_right (log_le_log (by positivity) hrk) 1).trans (shift_logs _ hk)
  have hrlog : removalHarm r ≤ 27 * (1 + log (k:ℝ))^2 := by
    have hu := pow_le_pow_left₀
      (show 0 ≤ 1 + log (r:ℝ) by linarith [log_natCast_nonneg r]) hlog 2
    linarith only [hu, removalHarm_log r hr]
  have hv := removalHarm_nonneg k
  have hw := removalHarm_nonneg r
  refine (shiftedBand_bound hc h m a r hm ha hr).trans ?_
  calc
    _ ≤ 12 * C * m * √((k:ℝ)^3) * (3 * (1 + log (k:ℝ))^2) *
          (27 * (1 + log (k:ℝ))^2) := by
      have hkc : removalHarm (overlapCut m) ≤ 3 * (1 + log (k:ℝ))^2 :=
        removalHarm_log _ hk
      have hv' := removalHarm_nonneg (overlapCut m)
      gcongr
    _ = _ := by unfold shiftPrice k; ring

end PrimeGeometry.Layers
