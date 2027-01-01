module

public import FrontWeight

/-!
# The cost of the two alternating endpoint errors

Write t = 15Ld. The two removal weights together cost at most t/3.
One factor of √t cancels the denominator from the endpoint bound.
The remaining √t multiplied by √L costs at most K² at the cubic cutoff.
-/

public section

namespace PrimeGeometry.Layers

open Real

/-- The cubic cutoff gives a saving of √L on the target scale. -/
theorem front_price {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n : ℕ, |alt n thetaError| ≤ C * √(n:ℝ))
    (m d e : ℕ) (hm : 2 ≤ m) (hp : FrontPair (shiftDepth m (15 * overlapLevel m)) d e)
    (he : e ≤ 2 * shiftDepth m (15 * overlapLevel m)) :
    |removalWeight d * removalWeight (5 * overlapLevel m) *
      (alt (m^2/(15*overlapLevel m*d)) thetaError -
       alt (m^2/(15*overlapLevel m*e)) thetaError)| * √(overlapLevel m:ℝ) ≤
      150*C*(m*log (m:ℝ)^2) := by
  let L := overlapLevel m
  let K := overlapCut m
  let t := 15*L*d
  let s := 15*L*e
  have hl : 1 ≤ L := Nat.succ_pos _
  have hd : 1 ≤ d := (Nat.zero_le _).trans_lt hp.1
  have ht : t ≤ 2*K^3 := by
    calc
      _ ≤ 15*L*(2*shiftDepth m (15*L)) :=
        Nat.mul_le_mul_left _ (hp.2.1.le.trans he)
      _ = 2 * (15*L*(shiftLimit m / (15*L))) := by unfold shiftDepth; ring
      _ ≤ 2 * shiftLimit m := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ _ := Nat.mul_le_mul_left _ (min_le_left _ _)
  have htk : t*L ≤ (K^2)^2 := by
    have hL : 2*L ≤ K := by change 2*L ≤ 5*L - 1; omega
    calc
      _ ≤ 2*K^3*L := Nat.mul_le_mul_right _ ht
      _ = K^3*(2*L) := by ring
      _ ≤ K^3*K := Nat.mul_le_mul_left _ hL
      _ = _ := by ring
  have hscale : √(t:ℝ) * √(L:ℝ) ≤ (15*log (m:ℝ))^2 := by
    refine le_trans (b := (K:ℝ)^2) ?_
      (pow_le_pow_left₀ (by positivity) (overlapCut_bound m hm) _)
    rw [← sqrt_mul (by positivity), sqrt_le_iff]
    exact ⟨by positivity, by exact_mod_cast htk⟩
  have hroot : √(t:ℝ) * √(↑(m^2/t):ℝ) ≤ (m:ℝ) := by
    rw [← sqrt_mul (by positivity), sqrt_le_iff]
    exact ⟨by positivity, by exact_mod_cast Nat.mul_div_le (m^2) t⟩
  have hw : |removalWeight d * removalWeight (5*L)| ≤ (t:ℝ)/3 := by
    rw [abs_mul]
    refine (mul_le_mul (removalWeight_le_self d hd) (removalWeight_le_self _ (by omega))
      (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold t
    push_cast
    ring
  have hdif : |alt (m^2/t) thetaError - alt (m^2/s) thetaError| ≤
      2*C*√(↑(m^2/t):ℝ) := by
    have hdiv : m^2/s ≤ m^2/t :=
      Nat.div_le_div_left (Nat.mul_le_mul_left _ hp.2.1.le) (by unfold t; positivity)
    rw [mul_assoc (2:ℝ), two_mul]
    refine (abs_sub _ _).trans (add_le_add (h _) ((h _).trans ?_))
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr hdiv)) hc
  rw [abs_mul]
  calc
    _ ≤ ((t:ℝ)/3) * (2*C*√(↑(m^2/t):ℝ)) * √(L:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hw hdif (abs_nonneg _) (by positivity))
        (sqrt_nonneg _)
    _ = (2*C/3) * (√(t:ℝ) * √(↑(m^2/t):ℝ)) * (√(t:ℝ) * √(L:ℝ)) := by
      linear_combination -(2*C/3 * √(↑(m^2/t):ℝ) * √(L:ℝ)) * sq_sqrt (Nat.cast_nonneg t)
    _ ≤ (2*C/3) * m * (15*log (m:ℝ))^2 := by gcongr
    _ = _ := by ring

end PrimeGeometry.Layers
