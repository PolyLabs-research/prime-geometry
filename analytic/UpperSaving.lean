module

public import UpperControl

/-!
# The cost of pairing on the target scale

The bounds on unmatched hits are uniform in x. In particular, after
multiplication by U³ they are still within the previous allowance for
a single step on the smaller rows.
-/

public section

namespace PrimeGeometry.Layers

open Finset Filter Real

private theorem small_edge (m U : ℕ) (hU : 2 ≤ U) (hm : U^5 ≤ m) :
    2*U ≤ m ∧
    (U:ℝ) * (U * (5 * (1 + log (m^2 : ℝ)))) * U^3 ≤
      21 * (m:ℝ) * (1 + log (U:ℝ)) * (1 + log (m:ℝ)) := by
  have hu : 1 ≤ U := by omega
  have h : 2*U ≤ m :=
    (Nat.mul_le_mul_right U hU).trans (by rw [← sq]; exact
      (Nat.pow_le_pow_right hu (by decide : 2 ≤ 5)).trans hm)
  refine ⟨h,?_⟩
  have hl := log_natCast_nonneg m
  have hy := log_natCast_nonneg U
  have hw : (U:ℝ)^5 ≤ m := by exact_mod_cast hm
  rw [log_pow]
  norm_num
  calc
    _ = (U:ℝ)^5 * (5 * (1 + 2*log (m:ℝ))) := by ring
    _ ≤ (m:ℝ) * (5 * (1 + 2*log (m:ℝ))) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ ≤ 21 * (m:ℝ) * 1 * (1 + log (m:ℝ)) := by
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hl, Nat.cast_nonneg (α := ℝ) m]
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hy

/-- For all offsets, including a prime-dependent stopping time, the
cost of replacing the large rows by paired differences is at most
C m log²(m) / (U³ √K) in both the last step and the entire change. -/
theorem paired_upper_saving :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      let a := 15 * overlapLevel m
      let r := shiftDepth m a
      let U := 2*a*r
      ∀ d e x : ℕ, 1 ≤ d → d < e → e ≤ 2*r →
        let w := (U:ℝ)^3 * √(overlapCut m:ℝ)
        let S := (m:ℝ) * log (m:ℝ)^2
        |upperJump m a r d e m x - pairedJump m a r d e x| * w ≤ C*S ∧
        |upperChange m a r d e m x - pairedChange m a r d e x| * w ≤ C*S := by
  obtain ⟨C,hC,h⟩ := reversal_scale
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with m hm
  intro a r U d e x hd he hg w S
  have ha : 1 ≤ a := by unfold a overlapLevel; omega
  have hl : 5*overlapLevel m ≤ a := by unfold a; omega
  have hr : 1 ≤ r := by omega
  have hU : 2 ≤ U := (Nat.le_mul_of_pos_right 2 ha).trans (Nat.le_mul_of_pos_right _ hr)
  obtain ⟨h₂,h₅⟩ := small_edge m U hU hm.1
  have h₁ : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  have hk := removalHarm_nonneg (overlapCut m)
  have hs := removalHarm_nonneg r
  have hm' : 0 ≤ log (m^2 : ℝ) := by exact_mod_cast log_natCast_nonneg (m^2)
  have hbig : (12 * removalHarm (overlapCut m) * removalHarm r + 2) *
      ((U:ℝ) * (U * (5 * (1 + log (m^2 : ℝ))))) * w ≤ C * S := by
    unfold w
    rw [← mul_assoc, mul_assoc _ (_ * _) (_ ^ 3)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅
      (by positivity)) (Real.sqrt_nonneg _)).trans hm.2
  refine ⟨?_,(mul_le_mul_of_nonneg_right
    (pairedChange_error m a r d e x ha hl hd he hg h₂) (by unfold w; positivity)).trans hbig⟩
  apply le_trans _ hbig
  apply mul_le_mul_of_nonneg_right _ (by unfold w; positivity)
  refine (pairedJump_error m a r d e x ha hl hd he hg h₂).trans ?_
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h₁) (by positivity)

private theorem join_charges (t s p w A B : ℝ) (hw : 0 ≤ w)
    (h : |t-s| * w ≤ A) (h' : |s-p| * w ≤ B) : |t-p| * w ≤ A+B := by
  have ht := abs_add_le (t-s) (s-p)
  rw [sub_add_sub_cancel] at ht
  exact (mul_le_mul_of_nonneg_right ht hw).trans (by rw [add_mul]; exact add_le_add h h')

/-- Compare the original reading directly with complete pairs. The
factor x for the whole change charges only the smaller rows. -/
theorem paired_reading_window :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      let a := 15 * overlapLevel m
      let r := shiftDepth m a
      ∀ d e x : ℕ, 1 ≤ d → d < e → e ≤ 2*r →
        let T := translateReading m a r d e thetaError
        let B := C * (m * log (m:ℝ)^2)
        |(T x - T 0) - pairedChange m a r d e x| * √(overlapCut m:ℝ) ≤ (x+1:ℝ) * B ∧
        (1 ≤ x → |(T x - T (x-1)) - pairedJump m a r d e x| * √(overlapCut m:ℝ) ≤ B) := by
  obtain ⟨D,hD,h⟩ := paired_upper_saving
  obtain ⟨F,hF,hf⟩ := reversal_scale
  refine ⟨F+D,by positivity,?_⟩
  filter_upwards [h, hf] with m hp hm
  intro a r d e x hd he hg T B
  let U := 2*a*r
  let S := (m:ℝ)*log (m:ℝ)^2
  let w := √(overlapCut m:ℝ)
  have ha : 1 ≤ a := by unfold a overlapLevel; omega
  have hl : 5*overlapLevel m ≤ a := by unfold a; omega
  have hr : 1 ≤ r := by omega
  have hU : 2 ≤ U := (Nat.le_mul_of_pos_right 2 ha).trans (Nat.le_mul_of_pos_right _ hr)
  have ht : a*e ≤ U := by
    unfold U
    rw [Nat.mul_assoc 2 a r, Nat.mul_left_comm 2 a r]
    exact Nat.mul_le_mul_left a hg
  have hcut : a*e ≤ m := by have := (small_edge m U hU hm.1).1; omega
  have hm' : 0 < m := (Nat.mul_pos ha (hd.trans he.le)).trans_le hcut
  have hdiv : m^2/m = m := by rw [sq, Nat.mul_div_cancel _ hm']
  have small (y : ℕ) : stepRows m a r d e y (m^2/m) * w ≤ F*S := by
    rw [hdiv]
    exact (mul_le_mul_of_nonneg_right
      (stepRows_root m a r d e y ha hl hd he hg hm.1) (sqrt_nonneg _)).trans hm.2
  have drop (t : ℝ) (hv : |t| * ((U:ℝ)^3 * w) ≤ D*S) : |t| * w ≤ D*S :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sqrt_nonneg _)
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ U by omega) : 1 ≤ (U:ℝ)))) (abs_nonneg t)).trans hv
  obtain ⟨hj,hc⟩ := hp d e x hd he hg
  constructor
  · have h₁ : |T x - T 0 - upperChange m a r d e m x| * w ≤ x * (F*S) := by
      unfold T
      rw [translateReading_sub _ _ _ _ _ _ ha hd he]
      refine (mul_le_mul_of_nonneg_right (upperChange_error m a r d e m x ha hd he hcut)
        (sqrt_nonneg _)).trans ?_
      rw [sum_mul]
      refine (sum_le_sum (fun i _ => small i)).trans_eq ?_
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
    refine (join_charges _ _ _ _ _ _ (sqrt_nonneg _) h₁ (drop _ hc)).trans ?_
    change _ ≤ (x+1:ℝ) * ((F+D)*S)
    have : 0 ≤ S := by unfold S; positivity
    linarith only [show 0 ≤ (x:ℝ)*D*S by positivity, show 0 ≤ F*S by positivity]
  · intro hx
    have h₁ := (mul_le_mul_of_nonneg_right (upperJump_error m a r d e m x ha hd he hcut hx)
      (sqrt_nonneg (overlapCut m:ℝ))).trans (small x)
    exact (join_charges _ _ _ _ _ _ (sqrt_nonneg _) h₁ (drop _ hj)).trans_eq (add_mul F D S).symm

end PrimeGeometry.Layers
