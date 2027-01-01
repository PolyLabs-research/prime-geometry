module

public import StretchBound

/-!
# Sharpness for general nonnegative data

For every prefix returning to zero, values chosen from 0 and 2 can
attain the entire variation of the prefix. This concerns arbitrary
sequences. It makes no assertion about actual prime log densities.
-/

public section

namespace PrimeGeometry.Layers

open Finset

/-- Choose the value above or below the reference level one according
to the direction of the next prefix step. Both bounds on the run mass
then hold with equality. -/
theorem runMass_sharp (p : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (ha : p a = 0) (hb : p b = 0) :
    ∃ v : ℕ → ℝ, (∀ q, v q = 0 ∨ v q = 2) ∧
      runMass p v a b = |∑ q ∈ Ico a b, p (q+1) * (v q - v (q+1))| ∧
      |∑ q ∈ Ico a b, p (q+1) * (v q - v (q+1))| =
        ∑ q ∈ Ico a b, |p (q+1) - p q| := by
  let v (q : ℕ) : ℝ := if p q ≤ p (q+1) then 2 else 0
  have hv (q : ℕ) : v q = 0 ∨ v q = 2 := by unfold v; split <;> simp
  have hunit (q : ℕ) : |v q - 1| = 1 := by
    rcases hv q with h | h <;> norm_num [h]
  have hstep (q : ℕ) : |p (q+1) - p q| = (p (q+1) - p q) * (v q - 1) := by
    unfold v
    split
    · rename_i h
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rename_i h
      rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
      ring
  let F (q : ℕ) := p q * (v q - 1)
  have hs : ∑ q ∈ Ico a b, p (q+1) * (v q - v (q+1)) =
      ∑ q ∈ Ico a b, |p (q+1) - p q| := by
    calc
      _ = ∑ q ∈ Ico a b, (|p (q+1) - p q| - (F (q+1) - F q)) := by
        refine sum_congr rfl fun q _ => ?_
        rw [hstep]
        unfold F
        ring
      _ = _ := by
        rw [sum_sub_distrib, sum_Ico_sub F hab]
        simp [F, ha, hb]
  have he := congrArg abs hs
  have hpos : 0 ≤ ∑ q ∈ Ico a b, |p (q+1) - p q| := sum_nonneg fun _ _ => abs_nonneg _
  rw [abs_of_nonneg hpos] at he
  refine ⟨v, hv, le_antisymm ?_ (runMass_lower p v a b), he⟩
  rw [he]
  simpa only [hunit, mul_one] using runMass_upper p v a b hab ha hb 1

end PrimeGeometry.Layers
