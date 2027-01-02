module

public import ClassTest
public import ClassSufficient

/-!
# Collect equal endpoint denominators within each valuation class

At a fixed endpoint b, a contribution from width u is possible exactly
when u divides b. The last endpoint A has a separate boundary coefficient.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

noncomputable def repeatSign (k b u : ℕ) : ℝ :=
  if u ∣ b ∧ padicValNat 2 u = k then (-1:ℝ)^(b/u+1) else 0

noncomputable def repeatWeight (U : ℕ) (g : ℕ → ℝ) (k b : ℕ) : ℝ :=
  2 * ∑ u ∈ Ioc 0 U, g u * repeatSign k b u

noncomputable def repeatTop (U A : ℕ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ u ∈ (Ioc 0 U).filter (fun u => padicValNat 2 u = k), g u * (-1:ℝ)^((A-1)/u)

noncomputable def repeatReading (U A : ℕ) (g : ℕ → ℝ) (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  repeatTop U A g k * x A + ∑ b ∈ Ioc 0 (A-1), repeatWeight U g k b * x b

private theorem repeat_multiple (u B k : ℕ) (hu : 0 < u) (hk : padicValNat 2 u = k)
    (x : ℕ → ℝ) :
    (∑ b ∈ Ioc 0 B, repeatSign k b u * x b) =
      ∑ q ∈ Ioc 0 (B/u), (-1:ℝ)^(q+1) * x (u*q) := by
  simp only [repeatSign, hk, and_true, ite_mul, zero_mul, ← sum_filter]
  refine sum_bij' (fun b _ => b/u) (fun q _ => u*q) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨h,hb⟩ := mem_filter.mp hb
    obtain ⟨hb₀,hb₁⟩ := mem_Ioc.mp h
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hb₀ hb) hu, Nat.div_le_div_right hb₁⟩
  · intro q hq
    obtain ⟨h₀,h₁⟩ := mem_Ioc.mp hq
    have hl := (Nat.le_div_iff_mul_le hu).mp h₁
    rw [mul_comm] at hl
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hu h₀,hl⟩,dvd_mul_right _ _⟩
  · exact fun b hb => Nat.mul_div_cancel' (mem_filter.mp hb).2
  · exact fun q _ => Nat.mul_div_cancel_left _ hu
  · intro b hb
    rw [Nat.mul_div_cancel' (mem_filter.mp hb).2]

theorem repeat_collect (U A : ℕ) (g x : ℕ → ℝ) (k : ℕ) :
    repeatReading U A g k x =
      ∑ u ∈ (Ioc 0 U).filter (fun u => padicValNat 2 u = k),
        g u * ((-1:ℝ)^((A-1)/u) * x A +
          2 * ∑ q ∈ Ioc 0 ((A-1)/u), (-1:ℝ)^(q+1) * x (u*q)) := by
  unfold repeatReading repeatTop repeatWeight
  simp only [mul_add, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  congr 1
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun u hu => ?_
  by_cases hk : padicValNat 2 u = k
  · rw [ite_eq_left hk]
    have h := repeat_multiple u (A-1) k (mem_Ioc.mp hu).1 hk x
    simp only [← mul_sum, h]
    ring
  · simp [repeatSign, hk]

theorem repeat_exact (m U A : ℕ) (g : ℕ → ℝ) (k : ℕ) (hA : 1 ≤ A) :
    (∑ u ∈ (Ioc 0 U).filter (fun u => padicValNat 2 u = k),
      g u * classEndpoint m A u) =
      repeatReading U A g k (fun b => thetaError (m^2/b)) := by
  rw [repeat_collect]
  refine sum_congr rfl fun u hu => ?_
  exact congrArg (g u * ·) (classEndpoint_quotient m A u (mem_Ioc.mp (mem_filter.mp hu).1).1 hA)

end PrimeGeometry.Layers
