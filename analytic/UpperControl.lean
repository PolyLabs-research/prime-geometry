module

public import UpperFold
public import UpperEdge
public import UpperForm

/-!
# The unmatched bands are cheap for any waiting time

Pair consecutive quotient hits at each width. For the whole change,
first fold the offsets into half a period. Each width u then pays
for at most u unmatched hits, even if the reversal comes very late.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real Filter

/-- Only the paired differences in one step. -/
noncomputable def pairedJump (m a r d e x : ℕ) : ℝ :=
  widthForm m a r d e (fun u => pairedAtom (bandDiff thetaError (m^2)) (a*e) m u x)

/-- Only the paired differences in the surviving part of each period. -/
noncomputable def pairedChange (m a r d e x : ℕ) : ℝ :=
  widthForm m a r d e (fun u => foldHits u x
    (pairedAtom (bandDiff thetaError (m^2)) (a*e) m u))

/-- A single width pays for at most u unmatched hits over any run. -/
theorem upperAtom_run_error (m A u x : ℕ) (hA : 1 ≤ A) (hu : 1 ≤ u) (hm : 2*u ≤ m) :
    let z := bandDiff thetaError (m^2)
    |(∑ y ∈ Ioc 0 x, upperAtom z A m u y) - foldHits u x (pairedAtom z A m u)| ≤
      ↑(min x u) * (5 * (1 + log (m^2 : ℝ))) := by
  intro z
  rw [upperAtom_fold z A m u x hA hu, foldHits, foldHits, ← sum_sub_distrib]
  let s := Ioc (x%(2*u)-u) (min (x%(2*u)) u)
  have hc : s.card ≤ min x u := by
    have := Nat.mod_le x (2*u)
    simp only [s, Nat.card_Ioc]
    omega
  have hl : 0 ≤ log (m^2 : ℝ) := by exact_mod_cast log_natCast_nonneg (m^2)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (5 * (1 + log (m^2 : ℝ))) fun y _ => ?_).trans ?_
  · rw [upperAtom_pair z A m u y hA hu, add_sub_cancel_left]
    exact edgeAtom_bound m A u y hA hu hm
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

private theorem price (u U : ℕ) (hu : 1 ≤ u) (hU : u ≤ U)
    {c : ℝ} (hc : 0 ≤ c) : c ≤ U * c / u := by
  rw [le_div_iff₀ (by positivity), mul_comm c]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hU) hc

/-- The cost of the unpaired hits in a single jump. -/
theorem pairedJump_error (m a r d e x : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (hm : 2*(2*a*r) ≤ m) :
    |upperJump m a r d e m x - pairedJump m a r d e x| ≤
      (12 * removalHarm (overlapCut m) * removalHarm r + 2) *
        (↑(2*a*r) * (5 * (1 + log (m^2 : ℝ)))) := by
  have hA := Nat.mul_pos ha (hd.trans he.le)
  have hm' : 0 ≤ log (m^2 : ℝ) := by exact_mod_cast log_natCast_nonneg (m^2)
  rw [upperJump_widths, pairedJump]
  apply widthForm_error m a r d e ha hl hd he hg _ _ (by positivity)
  intro u hu hU
  rw [upperAtom_pair _ _ _ _ _ hA hu, add_sub_cancel_left]
  exact (edgeAtom_bound m _ u x hA hu (by omega)).trans (price u _ hu hU (by positivity))

/-- An explicit bound for the entire change, independent of the offset. -/
theorem pairedChange_error (m a r d e x : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (hm : 2*(2*a*r) ≤ m) :
    |upperChange m a r d e m x - pairedChange m a r d e x| ≤
      (12 * removalHarm (overlapCut m) * removalHarm r + 2) *
        (↑(2*a*r) * (↑(2*a*r) * (5 * (1 + log (m^2 : ℝ))))) := by
  have hA := Nat.mul_pos ha (hd.trans he.le)
  have hm' : 0 ≤ log (m^2 : ℝ) := by exact_mod_cast log_natCast_nonneg (m^2)
  unfold upperChange pairedChange
  simp_rw [upperJump_widths]
  rw [widthForm_sum]
  apply widthForm_error m a r d e ha hl hd he hg _ _ (by positivity)
  intro u hu hU
  refine (upperAtom_run_error m _ u x hA hu (by omega)).trans ?_
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((min_le_right x u).trans hU)) (by positivity)).trans
    (price u _ hu hU (by positivity))

end PrimeGeometry.Layers
