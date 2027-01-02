module

public import RowStrip

/-!
# A full progression of columns is a sum of complete blocks

Restricting the column k to multiples of q turns d into lcm(d,q).
For q > 1 the exceptional k = 1 term disappears.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real
open ArithmeticFunction (moebius abs_moebius_le_one)
open scoped ArithmeticFunction.Moebius

noncomputable def foldMultiple (n D q : ℕ) : ℝ :=
  ∑ k ∈ Ioc D n with q ∣ k, directCoeff D k * directValue n k

theorem fold_progression (n d q : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q) (f : ℕ → ℝ) :
    (∑ j ∈ Ioc 0 (n/d) with q ∣ d*j, f (d*j)) =
      ∑ i ∈ Ioc 0 (n/(d.lcm q)), f (d.lcm q*i) := by
  let r := d.lcm q / d
  have hm : d * r = d.lcm q := Nat.mul_div_cancel' (Nat.dvd_lcm_left d q)
  have hr : 0 < r := Nat.div_pos
    (Nat.le_of_dvd (Nat.lcm_pos hd hq) (Nat.dvd_lcm_left d q)) hd
  have he (j : ℕ) : q ∣ d*j ↔ r ∣ j := by
    rw [show r = d.lcm q / d by rfl, Nat.div_dvd_iff_dvd_mul (Nat.dvd_lcm_left d q) hd,
      Nat.lcm_dvd_iff, and_iff_right (dvd_mul_right d j)]
  simp_rw [he]
  rw [← hm,← Nat.div_div_eq_div_mul]
  refine sum_bij' (fun j _ => j/r) (fun i _ => r*i) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨h,hdk⟩ := mem_filter.mp hk
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hdk) hr, Nat.div_le_div_right hu⟩
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
    have h := (Nat.le_div_iff_mul_le hr).mp hu
    rw [mul_comm] at h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hr hl,h⟩,dvd_mul_right _ _⟩
  · exact fun k hk => Nat.mul_div_cancel' (mem_filter.mp hk).2
  · exact fun j _ => Nat.mul_div_cancel_left _ hr
  · intro k hk
    rw [mul_assoc, Nat.mul_div_cancel' (mem_filter.mp hk).2]

theorem fold_multiple_exact (n D q : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ D) (hq : 1 < q) :
    foldMultiple n D q =
      ∑ d ∈ Ioc 0 D, (μ d:ℝ) * directBlock n (d.lcm q) := by
  have h := direct_invert n D (fun k => if q ∣ k then directValue n k else 0) hn hd
  have hx : ¬q ∣ 1 := by simp; omega
  simp only [ite_eq_right hx, zero_add, mul_ite, mul_zero, ← sum_filter] at h
  unfold foldMultiple
  rw [← h]
  refine sum_congr rfl fun d he => ?_
  rw [fold_progression _ _ _ (mem_Ioc.mp he).1 hq.le, direct_block_exact]

theorem fold_multiple_bound (n D q : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ D) (hq : 1 < q) :
    |foldMultiple n D q| ≤ D * (1 + log (n:ℝ)) := by
  rw [fold_multiple_exact n D q hn hd hq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Ioc 0 D, (1 + log (n:ℝ)) := by
      refine sum_le_sum fun d h => ?_
      rw [abs_mul]
      have hμ : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans
        (direct_block_bound _ _ (Nat.lcm_pos (mem_Ioc.mp h).1 hq.le))
    _ = _ := by simp; ring

end PrimeGeometry.Layers
