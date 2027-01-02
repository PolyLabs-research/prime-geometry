module

public import ReversalJump

/-!
# Absolute mass of a jump on a set of rows

Choose a sign on each row to realise the absolute sum. The resulting
sum at each scale u is bounded by the mass hypothesis B/u. Across the
old bands, consecutive differences of these sums telescope on each of
the two clipped intervals. The copied interval adds two more endpoints.
-/

public section

namespace PrimeGeometry.Layers

open Finset

/-- Realise arbitrary endpoint values as samples of a frozen band.
The auxiliary height is divisible by every index from a to 2a, so
taking a second quotient recovers the index exactly. -/
private theorem endpoint_bound (m a : ℕ) (ha : 1 ≤ a) (g : ℕ → ℝ) {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ q, a ≤ q → q ≤ 2*a → |g q| ≤ D) :
    |∑ q ∈ Ico a (2*a), bandWeight m q * (g q - g (q+1))| ≤
      12 * a * removalHarm (overlapCut m) * D := by
  let n := (2*a).factorial
  let z := fun j => g (min (2*a) (max a (n/j)))
  have hz (q : ℕ) (h₁ : a ≤ q) (h₂ : q ≤ 2*a) : z (n/q) = g q := by
    unfold z n
    rw [Nat.div_div_self (Nat.dvd_factorial (ha.trans h₁) h₂) (Nat.factorial_ne_zero _),
      max_eq_right h₁, min_eq_right h₂]
  have hs : (∑ q ∈ Ico a (2*a), bandWeight m q * (g q - g (q+1))) = frozenBand m a z n := by
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hq
    rw [bandDiff, hz q h₁ h₂.le, hz (q+1) (by omega) h₂]
  rw [hs]
  refine (frozenBand_bound_six m a n z hD (fun q _ =>
    h _ (le_min (by omega) (le_max_left _ _)) (min_le_left _ _))).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (depthWeight_mass (overlapCut m) (2*a)) (by norm_num : (0:ℝ) ≤ 6)) hD).trans_eq ?_
  push_cast
  ring

/-- The endpoint estimate applies to arbitrary signed values indexed by width. -/
theorem boundary_scalar (m a r d e : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (f : ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ u : ℕ, a ≤ u → u ≤ 2*a*r → |f u| ≤ B / u) :
    |-(∑ q ∈ Ico a (2*a), bandWeight m q * ∑ i ∈ Ioc 0 r,
        removalWeight i * (f (q*i) - f ((q+1)*i))) +
      removalWeight d * removalWeight (5 * overlapLevel m) * (f (a*e) - f (a*d))| ≤
      (12 * removalHarm (overlapCut m) * removalHarm r + 2) * B := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, add_mul]
  refine add_le_add ?_ ?_
  · let g := fun q => ∑ i ∈ Ioc 0 r, removalWeight i * f (q*i)
    have hs (q : ℕ) : (∑ i ∈ Ioc 0 r, removalWeight i * (f (q*i) - f ((q+1)*i))) =
        g q - g (q+1) := by simp only [g, mul_sub, sum_sub_distrib]
    have hr := removalHarm_nonneg r
    have hg' (q : ℕ) (h₁ : a ≤ q) (h₂ : q ≤ 2*a) :
        |g q| ≤ B / a * removalHarm r := by
      unfold g removalHarm
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
      rw [abs_mul]
      have hq := h (q*i) (h₁.trans (Nat.le_mul_of_pos_right _ hi)) (Nat.mul_le_mul h₂ hi')
      have hl' : (a:ℝ) * i ≤ ↑(q*i) := by exact_mod_cast Nat.mul_le_mul_right i h₁
      refine (mul_le_mul_of_nonneg_left (hq.trans
        (div_le_div_of_nonneg_left hb (by positivity) hl')) (abs_nonneg _)).trans_eq ?_
      ring
    simp_rw [hs]
    refine (endpoint_bound m a ha g (by positivity) hg').trans_eq ?_
    field_simp
  · have ht : a*e ≤ 2*a*r := by
      rw [mul_assoc, mul_left_comm]
      exact Nat.mul_le_mul_left a hg
    have hu := Nat.mul_le_mul_left a he.le
    have hp := Nat.mul_pos ha hd
    have hw : |removalWeight d * removalWeight (5 * overlapLevel m)| ≤ ↑(a*d) := by
      rw [abs_mul, Nat.cast_mul, mul_comm (a:ℝ)]
      have hl' : 1 ≤ 5*overlapLevel m := by unfold overlapLevel; omega
      exact mul_le_mul (removalWeight_le_self d hd)
        ((removalWeight_le_self _ hl').trans (Nat.cast_le.mpr hl)) (abs_nonneg _) (by positivity)
    have hv : 0 < (↑(a*d):ℝ) := by exact_mod_cast hp
    have had : a ≤ a*d := Nat.le_mul_of_pos_right _ hd
    have he' := (h (a*e) (had.trans hu) ht).trans
      (div_le_div_of_nonneg_left hb hv (Nat.cast_le.mpr hu))
    rw [abs_mul]
    refine (mul_le_mul hw ((abs_sub _ _).trans (add_le_add he' (h _ had (hu.trans ht))))
      (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring

/-- A mass bound at each dilation gives a uniform bound on the net jump,
with only the two harmonic factors and the cost of the copy endpoints. -/
theorem boundaryWeight_mass (m a r d e : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r)
    (S : Finset ℕ) (t : ℕ → ℕ) (w : ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ u : ℕ, 1 ≤ u → u ≤ 2*a*r → (∑ j ∈ S, |dilatedSign u (t j) * w j|) ≤ B / u) :
    (∑ j ∈ S, |boundaryWeight m a r d e (t j) * w j|) ≤
      (12 * removalHarm (overlapCut m) * removalHarm r + 2) * B := by
  let v := fun j => if 0 ≤ boundaryWeight m a r d e (t j) * w j then w j else -w j
  let f := fun u => ∑ j ∈ S, dilatedSign u (t j) * v j
  have hf (u : ℕ) (hu : 1 ≤ u) (hu' : u ≤ 2*a*r) : |f u| ≤ B / u := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h u hu hu'))
    refine sum_le_sum fun j _ => ?_
    unfold v
    split_ifs <;> simp
  have hs : (∑ j ∈ S, |boundaryWeight m a r d e (t j) * w j|) =
      ∑ j ∈ S, boundaryWeight m a r d e (t j) * v j := by
    refine sum_congr rfl fun j _ => ?_
    unfold v
    split_ifs with hj
    · exact abs_of_nonneg hj
    · rw [mul_neg, abs_of_neg (lt_of_not_ge hj)]
  rw [hs]
  refine (le_abs_self _).trans (le_of_eq_of_le ?_ (boundary_scalar m a r d e ha hl hd he hg f hb
    (fun u h₁ => hf u (ha.trans h₁))))
  congr 1
  simp only [boundaryWeight, add_mul, neg_mul, sum_mul, mul_assoc, sub_mul, sum_add_distrib,
    sum_neg_distrib]
  rw [sum_comm]
  simp only [← mul_sum, sum_sub_distrib, f]
  congr 2
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_sub_distrib]

end PrimeGeometry.Layers
