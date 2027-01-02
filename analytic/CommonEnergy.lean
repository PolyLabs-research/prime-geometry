module

public import CommonMean
public import CommonRun
public import CommonFull

/-!
# How much does grouping by powers of two cost on average?

Take absolute values after adding each class. Pointwise the square
of this cost is at most the number of classes times the sum of the
class squares. Averaging over the same starting offsets then replaces
the latter by the square of the signed reading.
-/

public section

namespace PrimeGeometry.Layers

open Finset

theorem width_classes_card (U : ℕ) :
    ((Ioc 0 U).image (padicValNat 2)).card ≤ Nat.log 2 U + 1 := by
  rw [← card_range (Nat.log 2 U + 1)]
  refine card_le_card ?_
  intro k hk
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
  obtain ⟨hp,hU⟩ := mem_Ioc.mp hu
  exact mem_range.mpr (Nat.lt_succ_of_le ((two_order_le u hp).trans (Nat.log_mono_right hU)))

/-- A pointwise estimate that still requires the actual class squares. -/
theorem class_cost_sq (U : ℕ) (g : ℕ → ℝ) :
    groupCost U (padicValNat 2) g ^ 2 ≤ (↑(Nat.log 2 U)+1) * classSquare U g := by
  refine (groupCost_energy U (padicValNat 2) g).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  exact_mod_cast width_classes_card U

/-- The logarithmic loss relative to the signed square is an average
bound over starting positions, with run length fixed. -/
theorem pairMean_class_cost (U b : ℕ) (F : ℕ → ℕ → ℝ)
    (h : ∀ u ∈ Ioc 0 U, ∀ t, F u (t+u) = -F u t) :
    pairMean (widthSteps (U^2)) (fun t => groupCost U (padicValNat 2) (fun u => F u t) ^ 2) b ≤
      (↑(Nat.log 2 U)+1) * pairMean (widthSteps (U^2)) (fun t => (∑ u ∈ Ioc 0 U, F u t)^2) b := by
  rw [pairMean_classSquare U b F h, ← pairMean_const_mul]
  exact pairMean_mono _ _ _ _ (fun t => class_cost_sq U (fun u => F u t))

/-- The result for the complete pairs on the larger rows. -/
theorem pairedRun_mean_cost (m a r d e x b : ℕ) (ha : 1 ≤ a) (he : 1 ≤ e) :
    let U := 2*a*r
    let F := pairedRun m a r d e x
    pairMean (widthSteps (U^2)) (fun t => groupCost U (padicValNat 2) (fun u => F u t) ^ 2) b ≤
      (↑(Nat.log 2 U)+1) * pairMean (widthSteps (U^2)) (fun t => (∑ u ∈ Ioc 0 U, F u t)^2) b := by
  intro U F
  exact pairMean_class_cost U b F fun u hu t =>
    pairedRun_flip m a r d e x u t ha he (mem_Ioc.mp hu).1

/-- With all rows restored, the signed square is exactly that of a
difference of translated readings, without a charge per step. -/
theorem fullRun_mean_cost (m a r d e x b : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (hm : a*e ≤ m^2+1) :
    let U := 2*a*r
    let F := fullRun m a r d e x
    let T := translateReading m a r d e thetaError
    pairMean (widthSteps (U^2)) (fun t => groupCost U (padicValNat 2) (fun u => F u t) ^ 2) b ≤
      (↑(Nat.log 2 U)+1) * pairMean (widthSteps (U^2)) (fun t => (T (t+x) - T t)^2) b := by
  intro U F T
  have hs (t : ℕ) : (∑ u ∈ Ioc 0 U, F u t) = T (t+x) - T t :=
    fullRun_sum m a r d e x t ha hl hd he hg hm
  simp_rw [← hs]
  exact pairMean_class_cost U b F fun u hu t =>
    fullRun_flip m a r d e x u t ha (hd.trans he.le) (mem_Ioc.mp hu).1

end PrimeGeometry.Layers
