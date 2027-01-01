module

public import MomentDyadic

/-! # Variation of a monotone function across paired quotient bands -/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- The difference in growth across the two quotient bands around 4r. -/
noncomputable def contrast (f : ℕ → ℝ) (n r : ℕ) : ℝ :=
  2*f (n/(4*r)) - f (n/(4*r-1)) - f (n/(4*r+1))

theorem contrast_sub (f g : ℕ → ℝ) (n r : ℕ) :
    contrast (fun k => f k - g k) n r = contrast f n r - contrast g n r := by
  unfold contrast
  ring

/-- The pair intervals are disjoint. Their absolute contrasts together
cost at most the total change between the outer endpoints. -/
theorem contrast_variation_Ico {f : ℕ → ℝ} (hf : Monotone f) {n R S : ℕ}
    (hR : 1 ≤ R) (hRS : R ≤ S) :
    ∑ r ∈ Ico R S, |contrast f n r| ≤ f (n/(4*R-1)) - f (n/(4*S-1)) := by
  let V (r : ℕ) := -f (n/(4*r-1))
  calc
    _ ≤ ∑ r ∈ Ico R S, (V (r+1) - V r) := by
      refine sum_le_sum fun r hr => ?_
      have hr₁ := hR.trans (mem_Ico.mp hr).1
      have ha : n/(4*r+1) ≤ n/(4*r) := Nat.div_le_div_left (by omega) (by omega)
      have hb : n/(4*r) ≤ n/(4*r-1) := Nat.div_le_div_left (by omega) (by omega)
      have hc : n/(4*(r+1)-1) ≤ n/(4*r+1) := Nat.div_le_div_left (by omega) (by omega)
      unfold contrast V
      rw [abs_le]
      constructor <;> linarith only [hf ha, hf hb, hf hc]
    _ = V S - V R := sum_Ico_sub V hRS
    _ = _ := neg_sub_neg _ _

/-- The same estimate holds on the truncated dyadic block. -/
theorem contrast_variation {f : ℕ → ℝ} (hf : Monotone f) (hf₀ : ∀ k, 0 ≤ f k)
    {m R : ℕ} (hR : 1 ≤ R) :
    ∑ r ∈ blockIndices m R, |contrast f (m^2) r| ≤ f (m^2 / (4*R-1)) := by
  have hs : blockIndices m R ⊆ Ico R (2*R) :=
    fun _ hr => mem_Ico.mpr (mem_filter.mp hr).2
  calc
    _ ≤ ∑ r ∈ Ico R (2*R), |contrast f (m^2) r| :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
    _ ≤ _ := (contrast_variation_Ico hf hR (by omega)).trans (sub_le_self _ (hf₀ _))

end PrimeGeometry.Layers
