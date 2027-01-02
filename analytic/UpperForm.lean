module

public import UpperTerms
public import ReversalWindow

/-!
# Combining the contributions from individual widths

The same linear combination works for a unit jump or a whole change.
A signed estimate at each width can therefore be used before taking
absolute values over widths.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real

/-- Combine the old endpoints and the two replacement endpoints. -/
noncomputable def widthForm (m a r d e : ℕ) (f : ℕ → ℝ) : ℝ :=
  -(∑ q ∈ Ico a (2*a), bandWeight m q * ∑ i ∈ Ioc 0 r,
    removalWeight i * (f (q*i) - f ((q+1)*i))) +
  removalWeight d * removalWeight (5 * overlapLevel m) * (f (a*e) - f (a*d))

theorem widthForm_sum (m a r d e : ℕ) (s : Finset ℕ) (v : ℕ → ℕ → ℝ) :
    (∑ y ∈ s, widthForm m a r d e (v y)) =
    widthForm m a r d e (fun u => ∑ y ∈ s, v y u) := by
  simp only [widthForm, sum_add_distrib, sum_neg_distrib]
  rw [sum_comm]
  simp only [← mul_sum, sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_sub_distrib]

theorem upperJump_widths (m a r d e b x : ℕ) :
    upperJump m a r d e b x =
      widthForm m a r d e (fun u => upperAtom (bandDiff thetaError (m^2)) (a*e) b u x) := by
  simp only [upperJump, widthForm, upperAtom, boundaryWeight, add_mul, neg_mul, sum_mul,
    mul_assoc, sub_mul, sum_add_distrib, sum_neg_distrib]
  rw [sum_comm]
  simp only [← mul_sum, sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_sub_distrib]

/-- Transfer an error estimate of B/u at each width. -/
theorem widthForm_error (m a r d e : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (f g : ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ u : ℕ, 1 ≤ u → u ≤ 2*a*r → |f u - g u| ≤ B / u) :
    |widthForm m a r d e f - widthForm m a r d e g| ≤
      (12 * removalHarm (overlapCut m) * removalHarm r + 2) * B := by
  have hs : widthForm m a r d e f - widthForm m a r d e g =
      widthForm m a r d e (fun u => f u - g u) := by
    unfold widthForm
    rw [add_sub_add_comm, ← neg_sub', ← mul_sub, ← sum_sub_distrib]
    congr 2
    · refine sum_congr rfl fun q _ => ?_
      rw [← mul_sub, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      ring
    · ring
  rw [hs]
  unfold widthForm
  exact boundary_scalar m a r d e ha hl hd he hg (fun u => f u - g u) hb (fun u h₁ => h u (ha.trans h₁))

end PrimeGeometry.Layers
