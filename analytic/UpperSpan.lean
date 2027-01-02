module

public import UpperControl

/-!
# Testing only intervals of offsets in one half-period

At each active width, the signed interval estimate controls both a
single step and a whole run. The constant is the same for the two.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem paired_single (z : ℕ → ℝ) (A b u x : ℕ) (hA : 1 ≤ A)
    (hu : 1 ≤ u) (hx : 1 ≤ x) {C : ℝ}
    (h : ∀ l k : ℕ, l ≤ k → k ≤ u →
      |∑ y ∈ Ioc l k, pairedAtom z A b u y| ≤ C) :
    |pairedAtom z A b u x| ≤ C := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx' : x ≤ u
    · have hs : Ioc (x-1) x = {x} := by
        ext y
        simp only [mem_Ioc, mem_singleton]
        omega
      simpa only [hs, sum_singleton] using h (x-1) x (by omega) hx'
    have flip (y : ℕ) : pairedAtom z A b u (y+u) = -pairedAtom z A b u y := by
      unfold pairedAtom
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun t ht => ?_
      have ht' := hA.trans (mem_Ico.mp (mem_filter.mp ht).1).1
      rw [Nat.add_comm y u, ← Nat.add_assoc, dilatedSign_shift u t y ht' hu, neg_mul]
    have hf := flip (x-u)
    rw [Nat.sub_add_cancel (by omega : u ≤ x)] at hf
    rw [hf, abs_neg]
    exact ih (x-u) (by omega) (by omega)

/-- A bound for each signed interval inside offsets 1 through u suffices
for both the final step and the accumulated change, however long the wait. -/
theorem paired_span_bound (m a r d e x : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (hx : 1 ≤ x)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ u : ℕ, a ≤ u → u ≤ 2*a*r → ∀ l k : ℕ, l ≤ k → k ≤ u →
      |∑ y ∈ Ioc l k, pairedAtom (bandDiff thetaError (m^2)) (a*e) m u y| ≤ B / u) :
    |pairedJump m a r d e x| ≤ (12 * removalHarm (overlapCut m) * removalHarm r + 2) * B ∧
    |pairedChange m a r d e x| ≤ (12 * removalHarm (overlapCut m) * removalHarm r + 2) * B := by
  constructor
  · unfold pairedJump widthForm
    refine boundary_scalar m a r d e ha hl hd he hg
      (fun u => pairedAtom (bandDiff thetaError (m^2)) (a*e) m u x) hb ?_
    intro u hu hU
    exact paired_single _ _ _ _ _ (Nat.mul_pos ha (hd.trans he.le))
      (ha.trans hu) hx (h u hu hU)
  · unfold pairedChange widthForm
    refine boundary_scalar m a r d e ha hl hd he hg
      (fun u => foldHits u x (pairedAtom (bandDiff thetaError (m^2)) (a*e) m u)) hb ?_
    intro u hu hU
    have hr := Nat.mod_lt x (by omega : 0 < 2*u)
    exact h u hu hU (x%(2*u)-u) (min (x%(2*u)) u) (by omega) (min_le_right _ _)

end PrimeGeometry.Layers
