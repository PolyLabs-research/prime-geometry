module

public import NestChain

/-!
# From nested samples to disjoint prime intervals

Truncate every chain at the same denominator A. A sample less its
terminal value is a sum of disjoint interval errors. In a class at
offset i from the original band, the interval at i+1 drops out.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- The coefficient of interval l in class k for a chain starting at h. -/
noncomputable def nestShellWeight (h k l : ℕ) : ℝ :=
  if h ≤ k ∧ k ≤ h+l then (2:ℝ)^(k-h-1) * (1 + ((k-h:ℕ):ℝ) - l) else 0

noncomputable def nestDelta (A p l : ℕ) (x : ℕ → ℝ) : ℝ :=
  x (min (p*2^l) A) - x (min (p*2^(l+1)) A)

theorem nest_step (h k l : ℕ) :
    nestShellWeight h k (l+1) = nestShellWeight h k l + nestFactor h k (l+1) := by
  unfold nestShellWeight nestFactor
  by_cases he : k = h+(l+1)
  · have hh : h ≤ k ∧ k ≤ h+(l+1) := by omega
    have hn : ¬(h ≤ k ∧ k ≤ h+l) := by omega
    rw [ite_eq_left hh, ite_eq_right hn, ite_eq_left hh, ite_eq_left he,
      show k-h = l+1 by omega]
    ring
  by_cases hc : h ≤ k ∧ k ≤ h+l
  · have h' : h ≤ k ∧ k ≤ h+(l+1) := by omega
    rw [ite_eq_left h', ite_eq_left hc, ite_eq_left h', ite_eq_right he, Nat.cast_add, Nat.cast_one]
    ring
  · have h' : ¬ (h ≤ k ∧ k ≤ h+(l+1)) := by omega
    simp [h',hc]

theorem nest_missing (h i : ℕ) : nestShellWeight h (h+i) (i+1) = 0 := by
  simp [nestShellWeight,add_comm]

private theorem nest_partial (h k T : ℕ) (z : ℕ → ℝ) :
    (∑ t ∈ range (T+1), nestFactor h k t * z t) =
      (∑ l ∈ range (T+1), nestShellWeight h k l * (z l - z (l+1))) +
        nestShellWeight h k T * z (T+1) := by
  induction T with
  | zero =>
    have h0 : nestShellWeight h k 0 = nestFactor h k 0 := by
      by_cases he : k = h
      · simp [nestShellWeight,nestFactor,he]
      · have hx : ¬ (h ≤ k ∧ k ≤ h) := by omega
        simp [nestShellWeight,nestFactor,hx]
    rw [sum_range_one,sum_range_one,h0]
    ring
  | succ l ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun i => nestShellWeight h k i * (z i - z (i+1))) (l+1),
      nest_step]
    ring

theorem nest_shell (A p k T : ℕ) (x : ℕ → ℝ) (hp : 1 ≤ p) (hA : A ≤ 2^T) :
    (∑ b ∈ Ioc 0 (A-1), repeatDyadic p b k * (x b - x A)) =
      ∑ l ∈ range T, nestShellWeight (padicValNat 2 p) k l * nestDelta A p l x := by
  rw [nest_chain A p k T (fun b => x b - x A) hp hA]
  let z := fun l : ℕ => x (min (p*2^l) A) - x A
  have hz (l : ℕ) : (if p*2^l < A then x (p*2^l) - x A else 0) = z l := by
    unfold z
    split_ifs with h
    · rw [min_eq_left h.le]
    · rw [min_eq_right (le_of_not_gt h),sub_self]
  have hd (l : ℕ) : nestDelta A p l x = z l - z (l+1) := by
    unfold z nestDelta
    ring
  simp only [hz, hd]
  have ht : z T = 0 := by
    unfold z
    rw [min_eq_right (hA.trans (Nat.le_mul_of_pos_left _ hp)),sub_self]
  cases T with
  | zero => simp
  | succ l => rw [nest_partial,ht,mul_zero,add_zero]

theorem nest_prime_interval (m A p l : ℕ) (hA : 1 ≤ A) (hp : 1 ≤ p) :
    nestDelta A p l (fun b => thetaError (m^2/b)) =
      ∑ j ∈ Ioc (m^2 / min (p*2^(l+1)) A) (m^2 / min (p*2^l) A),
        (thetaError j - thetaError (j-1)) := by
  have h : min (p*2^l) A ≤ min (p*2^(l+1)) A := by
    rw [pow_succ]
    apply min_le_min_right
    rw [← Nat.mul_assoc]; omega
  have hpos : 0 < min (p*2^l) A := lt_min (by positivity) hA
  suffices hs : ∀ a b : ℕ, a ≤ b →
      thetaError b - thetaError a = ∑ j ∈ Ioc a b, (thetaError j - thetaError (j-1)) from
    hs _ _ (Nat.div_le_div_left h hpos)
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ioc_succ_top hb, ← ih, Nat.add_sub_cancel]
    ring

end PrimeGeometry.Layers
