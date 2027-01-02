module

public import CommonParity
public import CommonBlocks

/-!
# Cross terms at the same starting offset

Each width u changes sign after u steps. A cross term between
two widths with different powers of two changes sign at a step
no larger than the product of the widths. One finite averaging
rule therefore removes every such cross term at once.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- An antiperiod that occurs among the shifts forces a zero mean. -/
theorem pairMean_antiperiod (s : List ℕ) (f : ℕ → ℝ) (u t : ℕ)
    (hu : u ∈ s) (h : ∀ x, f (x+u) = -f x) :
    pairMean s f t = 0 := by
  induction s generalizing t with
  | nil => simp at hu
  | cons v vs ih =>
    rcases List.mem_cons.mp hu with rfl | hv
    · have he : (fun x => f (u+x)) = (fun x => -f x) :=
        funext fun x => by rw [Nat.add_comm, h]
      have hf := pairMean_shift vs f u t
      rw [he, pairMean_neg, Nat.add_comm u t] at hf
      rw [pairMean, ← hf]
      ring
    · rw [pairMean, ih t hv, ih (t+v) hv]
      ring

theorem pairMean_mono (s : List ℕ) (f g : ℕ → ℝ) (t : ℕ)
    (h : ∀ x, f x ≤ g x) : pairMean s f t ≤ pairMean s g t := by
  induction s generalizing t with
  | nil => exact h t
  | cons v vs ih =>
    rw [pairMean, pairMean]
    exact div_le_div_of_nonneg_right (add_le_add (ih t) (ih (t+v))) (by norm_num)

/-- The two contributions can be evaluated at the very same offset. -/
theorem pairMean_cross_zero (U u v b : ℕ)
    (hu : u ∈ Ioc 0 U) (hv : v ∈ Ioc 0 U)
    (hne : padicValNat 2 u ≠ padicValNat 2 v) (f g : ℕ → ℝ)
    (hf : ∀ x, f (x+u) = -f x) (hg : ∀ x, g (x+v) = -g x) :
    pairMean (widthSteps (U^2)) (fun t => f t * g t) b = 0 := by
  obtain ⟨hu₁,hu₂⟩ := mem_Ioc.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_Ioc.mp hv
  obtain ⟨w,hw,hw',h⟩ := cross_flip u v hu₁ hv₁ hne f g hf hg
  refine pairMean_antiperiod _ _ w _ ?_ h
  simp only [widthSteps, mem_toList, mem_Ioc, sq]
  exact ⟨hw,hw'.trans (Nat.mul_le_mul hu₂ hv₂)⟩

/-- Keep all signed interactions within a class before squaring. -/
noncomputable def classSquare (U : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ (Ioc 0 U).image (padicValNat 2),
    (∑ u ∈ (Ioc 0 U).filter (fun u => padicValNat 2 u = k), g u)^2

private theorem expand_classes (U : ℕ) (g : ℕ → ℝ) :
    classSquare U g = ∑ u ∈ Ioc 0 U,
      ∑ v ∈ (Ioc 0 U).filter (fun v => padicValNat 2 v = padicValNat 2 u), g u * g v := by
  let s := Ioc 0 U
  unfold classSquare
  symm
  rw [← sum_fiberwise_of_maps_to (s := s) (fun _ => mem_image_of_mem (padicValNat 2)) _]
  refine sum_congr rfl fun k _ => ?_
  rw [sq, sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [(mem_filter.mp hu).2, mul_sum]

/-- An exact sum of squares for any family with the width sign flips. -/
theorem pairMean_classSquare (U b : ℕ) (F : ℕ → ℕ → ℝ)
    (h : ∀ u ∈ Ioc 0 U, ∀ t, F u (t+u) = -F u t) :
    pairMean (widthSteps (U^2)) (fun t => (∑ u ∈ Ioc 0 U, F u t)^2) b =
    pairMean (widthSteps (U^2)) (fun t => classSquare U (fun u => F u t)) b := by
  simp only [expand_classes, sq, sum_mul, mul_sum, pairMean_sum]
  refine sum_congr rfl fun u hu => ?_
  symm
  rw [sum_filter]
  refine sum_congr rfl fun v hv => ?_
  split_ifs with he
  · simp only [mul_comm]
  simpa only [sq] using (pairMean_cross_zero U v u b hv hu he _ _ (h v hv) (h u hu)).symm

end PrimeGeometry.Layers
