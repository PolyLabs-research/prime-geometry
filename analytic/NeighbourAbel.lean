module

public import OverlapWeight

/-!
# Summing signed weights over unequal bands

For the real interval (n/(q+1), n/q], the lengths decrease with q.
Abel summation bounds the weighted sum of lengths using just the first
length and a uniform bound on the partial sums of the weights.
-/

public section

namespace PrimeGeometry.Layers

open Finset

/-- Abel summation on a finite interval with nonnegative decreasing lengths. -/
theorem decreasing_band_bound (w v : ℕ → ℝ) (a b : ℕ)
    (hv : ∀ q ≥ a, 0 ≤ v q) (hd : ∀ q ≥ a, v (q+1) ≤ v q)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ t, |∑ q ∈ Ico a t, w q| ≤ D) :
    |∑ q ∈ Ico a b, w q * v q| ≤ D * v a := by
  by_cases hab : a ≤ b
  · let P (t : ℕ) := ∑ q ∈ Ico a t, w q
    let S (t : ℕ) := ∑ q ∈ Ico a t, w q * v q
    have hp (t : ℕ) : |P t| ≤ D := h t
    have he : |S b - P b * v b| ≤ D * (v a - v b) := by
      induction b, hab using Nat.le_induction with
      | base => simp [S, P]
      | succ t ht ih =>
        have hstep : S (t+1) - P (t+1) * v (t+1) =
            S t - P t * v t + P (t+1) * (v t - v (t+1)) := by
          unfold S P
          rw [sum_Ico_succ_top ht, sum_Ico_succ_top ht]
          ring
        rw [hstep]
        refine (abs_add_le _ _).trans ?_
        have hdiff := sub_nonneg.mpr (hd t ht)
        rw [abs_mul, abs_of_nonneg hdiff]
        refine (add_le_add ih (mul_le_mul_of_nonneg_right (hp _) hdiff)).trans ?_
        exact le_of_eq (by ring)
    change |S b| ≤ _
    calc
      _ = |S b - P b * v b + P b * v b| := by rw [sub_add_cancel]
      _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (hv b hab)]
        refine (add_le_add he (mul_le_mul_of_nonneg_right (hp b) (hv b hab))).trans ?_
        exact le_of_eq (by ring)
  · rw [Ico_eq_empty_of_le (le_of_not_ge hab), sum_empty, abs_zero]
    exact mul_nonneg hD (hv a le_rfl)

/-- Cancellation of the signed real lengths costs at most D times n/a²,
uniformly in the number of bands. -/
theorem smooth_band_bound (w : ℕ → ℝ) (n a b : ℕ) (ha : 1 ≤ a)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ t, |∑ q ∈ Ico a t, w q| ≤ D) :
    |∑ q ∈ Ico a b, w q * ((n:ℝ) / q - (n:ℝ) / ((q:ℝ)+1))| ≤
      D * (n:ℝ) / (a:ℝ)^2 := by
  let v (q : ℕ) := (n:ℝ) / q - (n:ℝ) / ((q:ℝ)+1)
  have pos (q : ℕ) (hq : a ≤ q) : 0 < (q:ℝ) := by
    exact_mod_cast (show 0 < q by omega)
  have eq (q : ℕ) (hq : a ≤ q) : v q = (n:ℝ) / ((q:ℝ) * (q+1)) := by
    have hq' := pos q hq
    unfold v
    field_simp
    ring
  have hv (q : ℕ) (hq : a ≤ q) : 0 ≤ v q := by
    rw [eq q hq]
    positivity
  have hd (q : ℕ) (hq : a ≤ q) : v (q+1) ≤ v q := by
    rw [eq q hq, eq (q+1) (by omega)]
    have hq' := pos q hq
    gcongr <;> omega
  refine (decreasing_band_bound w v a b hv hd hD h).trans ?_
  rw [eq a le_rfl, ← mul_div_assoc, sq]
  have ha' := pos a le_rfl
  gcongr
  linarith

end PrimeGeometry.Layers
