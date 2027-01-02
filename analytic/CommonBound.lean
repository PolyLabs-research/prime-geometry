module

public import CommonEnergy
public import UpperSaving

/-!
# Tests at the original starting point

The estimates here use no averaging over starting positions. In the
larger-row estimate the grouped contribution keeps exactly the folded
interval at each width and pays only for the unmatched hits.
-/

public section

namespace PrimeGeometry.Layers

open Finset Real

/-- At a given offset, grouping the complete pairs never costs more
than taking each width separately. Any grouping key is allowed. -/
theorem grouped_paired_bounds (m a r d e x : ℕ) (key : ℕ → ℕ)
    (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) :
    let z := bandDiff thetaError (m^2)
    let g := fun u => pairedRun m a r d e x u 0
    |pairedChange m a r d e x| ≤ groupCost (2*a*r) key g ∧
      groupCost (2*a*r) key g ≤ ∑ u ∈ Ioc 0 (2*a*r),
        |mergedWidth m a r d e u| * |foldHits u x (pairedAtom z (a*e) m u)| := by
  intro z g
  rw [← pairedRun_sum m a r d e x ha hl hd he hg]
  obtain ⟨h₁,h₂⟩ := groupCost_bounds (2*a*r) key g
  refine ⟨h₁,h₂.trans_eq (sum_congr rfl fun u hu => ?_)⟩
  unfold g
  rw [pairedRun_folded _ _ _ _ _ _ _ ha (hd.trans he.le) (mem_Ioc.mp hu).1, abs_mul]

/-- The larger rows are controlled by any grouped test plus one
allowance for unmatched hits, independent of the length of the run. -/
theorem grouped_upper_bound (m a r d e x : ℕ) (key : ℕ → ℕ)
    (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (hm : 2*(2*a*r) ≤ m) :
    let U := 2*a*r
    |upperChange m a r d e m x| ≤
      groupCost U key (fun u => pairedRun m a r d e x u 0) +
        (12 * removalHarm (overlapCut m) * removalHarm r + 2) *
          ((U:ℝ) * (U * (5 * (1 + log (m^2 : ℝ))))) := by
  intro U
  have h := sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans
    (pairedChange_error m a r d e x ha hl hd he hg hm))
  exact h.trans (add_le_add (grouped_paired_bounds m a r d e x key ha hl hd he hg).1 le_rfl)

/-- A test on all the rows at an actual first reversal. No cost for
the smaller rows needs to be added to this particular test. -/
theorem firstReversal_class_test (m a r d e x : ℕ)
    (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (hm : a*e ≤ m^2+1)
    (hx : FirstReversal (translateReading m a r d e thetaError) x) :
    let U := 2*a*r
    let g := fun u => fullRun m a r d e x u 0
    let T := translateReading m a r d e thetaError
    (|T 0| + |T x|)^2 ≤ (↑(Nat.log 2 U)+1) * classSquare U g := by
  intro U g T
  have h : |T 0| + |T x| = |∑ u ∈ Ioc 0 U, g u| := by
    unfold U g T
    rw [fullRun_sum _ _ _ _ _ _ _ ha hl hd he hg hm, Nat.zero_add, firstReversal_abs_sub hx]
  rw [h]
  exact (pow_le_pow_left₀ (abs_nonneg _)
    (groupCost_bounds U (padicValNat 2) g).1 2).trans (class_cost_sq U g)

end PrimeGeometry.Layers
