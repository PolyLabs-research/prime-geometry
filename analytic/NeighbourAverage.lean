module

public import NeighbourDensity

/-!
# An exact decomposition into neighbouring density comparisons

Subtract the mean weight per row in the block. The resulting prefix
vanishes at both endpoints. Summation by parts now leaves the differences
of neighbouring prime densities and a single term for the entire block.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem telescope (f : ℕ → ℝ) (a : ℕ) :
    ∑ q ∈ Ico a (2*a), (f q - f (q+1)) = f a - f (2*a) := by
  simpa only [neg_sub_neg] using sum_Ico_sub (fun i => -f i) (by omega : a ≤ 2*a)

/-- The number of rows in each band is the weight for the block average. -/
theorem centredPrefix_end (m a : ℕ) (ha : 1 ≤ a) (hm : 2*a ≤ m) :
    centredPrefix m a (2*a) = 0 := by
  have hl : ∑ q ∈ Ico a (2*a), bandLength m q = blockLength m a :=
    telescope (fun q => (↑(m^2/q : ℕ) : ℝ)) a
  unfold centredPrefix
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  rw [hl, meanWeight, div_mul_cancel₀ _ (blockLength_pos m a ha hm).ne']
  exact sub_self _

private theorem centred_prime_sum (m a : ℕ) (ha : 1 ≤ a) (hm : 2*a ≤ m) :
    neighbourComparison m a =
      ∑ q ∈ Ico a (2*a), (bandWeight m q - meanWeight m a) * bandPrime m q := by
  let F (q : ℕ) := centredPrefix m a q * bandDensity m q
  have hF : F a - F (2*a) = 0 := by
    unfold F
    rw [centredPrefix_end m a ha hm]
    simp [centredPrefix]
  calc
    _ = ∑ q ∈ Ico a (2*a),
        ((bandWeight m q - meanWeight m a) * bandPrime m q + (F q - F (q+1))) := by
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨hl,hu⟩ := mem_Ico.mp hq
      have hs : centredPrefix m a (q+1) = centredPrefix m a q +
          (bandWeight m q - meanWeight m a) * bandLength m q := by
        unfold centredPrefix
        rw [sum_Ico_succ_top hl]
      have hd : bandLength m q * bandDensity m q = bandPrime m q :=
        mul_div_cancel₀ _ (bandLength_pos m q (ha.trans hl) (hu.trans_le hm)).ne'
      unfold F
      rw [hs, ← hd]
      ring
    _ = _ := by rw [sum_add_distrib, telescope, hF, add_zero]

/-- The signed prime error of a full block splits into the centred
comparison and the mean density error times the drift of the weights. -/
theorem neighbour_identity (m a : ℕ) (ha : 1 ≤ a) (hm : 2*a ≤ m) :
    bandTotal m a (2*a) thetaError =
      neighbourComparison m a + (blockDensity m a - 1) * blockDrift m a := by
  have hp : ∑ q ∈ Ico a (2*a), bandPrime m q =
      Chebyshev.theta (↑(m^2/a : ℕ)) - Chebyshev.theta (↑(m^2/(2*a) : ℕ)) :=
    telescope (fun q => Chebyshev.theta (↑(m^2/q : ℕ))) a
  have he (q : ℕ) : bandDiff thetaError (m^2) q = bandPrime m q - bandLength m q := by
    unfold bandPrime bandLength bandDiff thetaError
    ring
  rw [bandTotal, centred_prime_sum m a ha hm]
  simp only [he, mul_sub, sub_mul, sum_sub_distrib, ← mul_sum]
  rw [hp, meanWeight, blockDensity, blockDrift]
  ring

end PrimeGeometry.Layers
