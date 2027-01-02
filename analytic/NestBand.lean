module

public import NestShell

/-!
# The signed reading as one common value and disjoint intervals

Extend the band weight by zero at both ends when taking its jumps.
The common value is multiplied by the raw total of the class.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

noncomputable def nestJump (m a p : ℕ) : ℝ :=
  ∑ q ∈ Ico a (2*a), bandWeight m q *
    ((if p = q+1 then (1:ℝ) else 0) - (if p = q then (1:ℝ) else 0))

noncomputable def nestRaw (U : ℕ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ u ∈ (Ioc 0 U).filter (fun u => padicValNat 2 u = k), g u

theorem nest_jump (m a : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ Icc a (2*a), nestJump m a p * f p) =
      -(∑ q ∈ Ico a (2*a), bandWeight m q * (f q - f (q+1))) := by
  simp only [nestJump,sum_mul]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp hq
  have h₀ : q ∈ Icc a (2*a) := mem_Icc.mpr ⟨hl,hu.le⟩
  have h₁ : q+1 ∈ Icc a (2*a) := mem_Icc.mpr ⟨by omega,hu⟩
  simp only [mul_assoc,sub_mul,ite_mul,zero_mul,one_mul,← mul_sum,sum_sub_distrib]
  simp [h₀,h₁]
  ring

theorem nest_location (m a r d e k b : ℕ) (ha : a = 15 * overlapLevel m)
    (hde : FrontPair r d e) (hg : e ≤ 2*r) (hgap : a*e ≤ (a+1)*d)
    (hb : 1 ≤ b) (hlt : b < a*e) :
    repeatWeight (2*a*r) (mergedWidth m a r d e) k b =
      2 * ∑ p ∈ Icc a (2*a), nestJump m a p * repeatDyadic p b k := by
  rw [repeat_band _ _ _ _ _ _ _ ha hde hg hgap hb hlt,
    nest_jump m a (fun p => repeatDyadic p b k), mul_neg]

theorem nest_center (U A k : ℕ) (g x : ℕ → ℝ) :
    repeatReading U A g k x = nestRaw U g k * x A +
      ∑ b ∈ Ioc 0 (A-1), repeatWeight U g k b * (x b - x A) := by
  unfold nestRaw repeatReading
  rw [← repeat_conserve]
  simp only [mul_sub, sum_sub_distrib, add_mul, sum_mul]
  ring

theorem nest_reading (m a r d e k T : ℕ) (x : ℕ → ℝ) (ha : a = 15 * overlapLevel m)
    (hde : FrontPair r d e) (hg : e ≤ 2*r) (hgap : a*e ≤ (a+1)*d) (ht : a*e ≤ 2^T) :
    let g := mergedWidth m a r d e
    repeatReading (2*a*r) (a*e) g k x =
      nestRaw (2*a*r) g k * x (a*e) +
      2 * ∑ l ∈ range T, ∑ p ∈ Icc a (2*a),
        nestShellWeight (padicValNat 2 p) k l * (nestJump m a p * nestDelta (a*e) p l x) := by
  intro g
  have ha' : 1 ≤ a := by unfold overlapLevel at ha; omega
  rw [nest_center]
  congr 1
  have h : ∀ b ∈ Ioc 0 (a*e-1), repeatWeight (2*a*r) g k b * (x b - x (a*e)) =
      2 * ∑ p ∈ Icc a (2*a), nestJump m a p *
        (repeatDyadic p b k * (x b - x (a*e))) := by
    intro b hb
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hb
    unfold g
    rw [nest_location m a r d e k b ha hde hg hgap hp (by omega)]
    simp only [sum_mul,mul_sum,mul_assoc]
  rw [sum_congr rfl h,← mul_sum]
  congr 1
  rw [sum_comm, sum_comm (s := range T)]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sum, nest_shell _ _ _ _ _ (ha'.trans (mem_Icc.mp hp).1) ht, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end PrimeGeometry.Layers
