module

public import UpperWeights

/-!
# Paired changes under a common translation

Fix a run of x consecutive steps. Translating the starting point by u
negates the complete paired contribution of width u. At starting point
zero the sum over widths recovers the original paired change.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- Contribution from width u to the x steps immediately after b. -/
noncomputable def pairedRun (m a r d e x u b : ℕ) : ℝ :=
  mergedWidth m a r d e u * ∑ y ∈ Ioc 0 x,
    pairedAtom (bandDiff thetaError (m^2)) (a*e) m u (b+y)

private theorem pairedAtom_shift (z : ℕ → ℝ) (A b u y : ℕ) (hA : 1 ≤ A) (hu : 1 ≤ u) :
    pairedAtom z A b u (y+u) = -pairedAtom z A b u y := by
  unfold pairedAtom
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun t ht => ?_
  have ht' := hA.trans (mem_Ico.mp (mem_filter.mp ht).1).1
  rw [Nat.add_comm y u, ← Nat.add_assoc, dilatedSign_shift u t y ht' hu, neg_mul]

/-- Advancing the start by one width flips every pair in the run. -/
theorem pairedRun_flip (m a r d e x u b : ℕ) (ha : 1 ≤ a) (he : 1 ≤ e) (hu : 1 ≤ u) :
    pairedRun m a r d e x u (b+u) = -pairedRun m a r d e x u b := by
  unfold pairedRun
  rw [← mul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [Nat.add_right_comm b u y, pairedAtom_shift _ _ _ _ _ (Nat.mul_pos ha he) hu]

/-- At start zero we may discard full periods and fold the remaining steps. -/
theorem pairedRun_folded (m a r d e x u : ℕ) (ha : 1 ≤ a) (he : 1 ≤ e) (hu : 1 ≤ u) :
    pairedRun m a r d e x u 0 = mergedWidth m a r d e u *
      foldHits u x (pairedAtom (bandDiff thetaError (m^2)) (a*e) m u) := by
  simp only [pairedRun, Nat.zero_add]
  congr 1
  exact sum_foldHits u x hu _ (fun y _ => pairedAtom_shift _ _ _ _ y (Nat.mul_pos ha he) hu)

/-- The merged widths of the run starting at zero sum to the paired change. -/
theorem pairedRun_sum (m a r d e x : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) :
    (∑ u ∈ Ioc 0 (2*a*r), pairedRun m a r d e x u 0) = pairedChange m a r d e x := by
  rw [pairedChange, widthForm_merged m a r d e ha hl hd he hg]
  exact sum_congr rfl fun u hu =>
    pairedRun_folded m a r d e x u ha (hd.trans he.le) (mem_Ioc.mp hu).1

end PrimeGeometry.Layers
