module

public import UpperSpan

/-!
# A bound at the actual common offset

Merge coincident widths before taking absolute values. Keep the signed
sum of all complete pairs at each width and the common offset x.
This avoids charging the worst interval to every width.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- The total coefficient at one width, with all its sources combined. -/
noncomputable def mergedWidth (m a r d e u : ℕ) : ℝ :=
  widthForm m a r d e (fun v => if v = u then 1 else 0)

private theorem width_smul (m a r d e : ℕ) (g : ℕ → ℝ) (c : ℝ) :
    widthForm m a r d e g * c = widthForm m a r d e (fun v => g v * c) := by
  simp only [widthForm, add_mul, neg_mul, sum_mul, mul_assoc, sub_mul]

/-- The width expansion uses a single coefficient for each distinct width. -/
theorem widthForm_merged (m a r d e : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (f : ℕ → ℝ) :
    widthForm m a r d e f =
      ∑ u ∈ Ioc 0 (2*a*r), mergedWidth m a r d e u * f u := by
  simp_rw [mergedWidth, width_smul]
  rw [widthForm_sum]
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm ?_ (abs_nonneg _)
  refine (widthForm_error m a r d e ha hl hd he hg _ _ (le_refl 0) ?_).trans_eq (mul_zero _)
  intro u hu hU
  simp [ite_mul, mem_Ioc, show 0 < u from hu, hU]

/-- Sufficient cost for the whole larger-row change at a specified
offset. Only the folded intervals selected by that offset occur. -/
theorem paired_common_offset (m a r d e x : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (hm : 2*(2*a*r) ≤ m) :
    let z := bandDiff thetaError (m^2)
    |upperChange m a r d e m x| ≤
      ∑ u ∈ Ioc 0 (2*a*r), |mergedWidth m a r d e u| *
        (|foldHits u x (pairedAtom z (a*e) m u)| +
          ↑(min x u) * (5 * (1 + Real.log (m^2 : ℝ)))) := by
  intro z
  unfold upperChange
  simp_rw [upperJump_widths]
  rw [widthForm_sum, widthForm_merged m a r d e ha hl hd he hg]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
  obtain ⟨hu,hU⟩ := mem_Ioc.mp hu
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := upperAtom_run_error m (a*e) u x (Nat.mul_pos ha (hd.trans he.le)) hu (by omega)
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans h)

end PrimeGeometry.Layers
