module

public import RepeatSparse

/-!
# The common coefficient and the exact cost of a pointwise envelope

Testing all signs on the classes captures the worst case with one
shared value per denominator, even when many classes use that value.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

private theorem repeat_const (t : ℕ) :
    (-1:ℝ)^t + 2 * (∑ q ∈ Ioc 0 t, (-1:ℝ)^(q+1)) = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le t), pow_succ, pow_succ, pow_succ]
    linarith

/-- Each width distributes its coefficient between the common and interior endpoints. -/
theorem repeat_conserve (U A : ℕ) (g : ℕ → ℝ) (k : ℕ) :
    repeatTop U A g k + (∑ b ∈ Ioc 0 (A-1), repeatWeight U g k b) =
      ∑ u ∈ (Ioc 0 U).filter (fun u => padicValNat 2 u = k), g u := by
  have h := repeat_collect U A g (fun _ => 1) k
  simp only [repeat_const, repeatReading, mul_one] at h
  exact h

noncomputable def repeatMatrix (U A : ℕ) (g : ℕ → ℝ) (k b : ℕ) : ℝ :=
  if b = A then repeatTop U A g k else repeatWeight U g k b

theorem repeat_matrix (U A : ℕ) (g : ℕ → ℝ) (k : ℕ) (x : ℕ → ℝ) (hA : 1 ≤ A) :
    (∑ b ∈ Ioc 0 A, repeatMatrix U A g k b * x b) = repeatReading U A g k x := by
  have h : Ioc 0 A = insert A (Ioc 0 (A-1)) := by
    ext b
    simp only [mem_insert,mem_Ioc]
    omega
  rw [h,sum_insert (by simp only [mem_Ioc]; omega),repeatReading]
  congr 1
  · simp [repeatMatrix]
  · refine sum_congr rfl fun b hb => ?_
    have := (mem_Ioc.mp hb).2
    simp [repeatMatrix, show b ≠ A by omega]

theorem repeat_cost (m d e : ℕ) (he : 1 ≤ e) :
    let a := 15*overlapLevel m
    let r := shiftDepth m a
    let U := 2*a*r
    let A := a*e
    endpointCost m d e =
      ∑ k ∈ (Ioc 0 U).image (padicValNat 2),
        |∑ b ∈ Ioc 0 A, repeatMatrix U A (mergedWidth m a r d e) k b *
          thetaError (m^2/b)| := by
  intro a r U A
  have hA : 1 ≤ A := Nat.mul_pos (by unfold a overlapLevel; omega : 1 ≤ a) he
  unfold endpointCost groupCost
  refine sum_congr rfl fun k _ => ?_
  rw [repeat_exact _ _ _ _ _ hA,repeat_matrix _ _ _ _ (fun b => thetaError (m^2/b)) hA]

private theorem repeat_abs_test (s : Finset ℕ) (y : ℕ → ℝ) {C : ℝ} :
    (∑ i ∈ s, |y i|) ≤ C ↔
    ∀ v : ℕ → ℝ, (∀ i ∈ s, |v i| = 1) → (∑ i ∈ s, v i * y i) ≤ C := by
  constructor
  · intro h v hv
    refine le_trans (sum_le_sum fun i hi => (le_abs_self _).trans_eq ?_) h
    rw [abs_mul, hv i hi, one_mul]
  · intro h
    refine le_trans (le_of_eq ?_) (h (fun i => if y i < 0 then -1 else 1)
      (by intro i _; split <;> norm_num))
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [abs_of_neg hi,neg_one_mul]
    · rw [abs_of_nonneg (le_of_not_gt hi),one_mul]

private theorem repeat_swap (s t : Finset ℕ) (D : ℕ → ℕ → ℝ) (x v : ℕ → ℝ) :
    (∑ i ∈ s, v i * ∑ j ∈ t, D i j * x j) =
      ∑ j ∈ t, (∑ i ∈ s, v i * D i j) * x j := by
  simp only [mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

/-- Exact finite test for the worst case over independently chosen samples.
The right hand side uses just one sign per class. -/
theorem repeat_dual (s t : Finset ℕ) (D : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    (hw : ∀ j ∈ t, 0 ≤ w j) (C : ℝ) :
    (∀ x : ℕ → ℝ, (∀ j ∈ t, |x j| ≤ w j) →
      (∑ i ∈ s, |∑ j ∈ t, D i j * x j|) ≤ C) ↔
    (∀ v : ℕ → ℝ, (∀ i ∈ s, |v i| = 1) →
      (∑ j ∈ t, |∑ i ∈ s, v i * D i j| * w j) ≤ C) := by
  constructor
  · intro h v hv
    let f := fun j => ∑ i ∈ s, v i * D i j
    let x := fun j => if f j < 0 then -w j else w j
    have hx : ∀ j ∈ t, |x j| ≤ w j := by
      intro j hj
      unfold x
      split <;> simp [abs_of_nonneg (hw j hj)]
    have h₁ := (repeat_abs_test _ _).mp (h x hx) v hv
    rw [repeat_swap] at h₁
    refine le_trans (le_of_eq ?_) h₁
    refine sum_congr rfl fun j _ => ?_
    change |f j| * w j = f j * x j
    unfold x
    split_ifs with hj
    · rw [abs_of_neg hj,neg_mul,mul_neg]
    · rw [abs_of_nonneg (le_of_not_gt hj)]
  · intro h x hx
    apply (repeat_abs_test _ _).mpr
    intro v hv
    rw [repeat_swap]
    refine le_trans (sum_le_sum fun j hj => (le_abs_self _).trans ?_) (h v hv)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx j hj) (abs_nonneg _)

end PrimeGeometry.Layers
