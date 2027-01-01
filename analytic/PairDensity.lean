module

public import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Density of the paired bands

Partial sums with alternating signs at the odd denominators bound
the number of rows in the complementary bands from below and above.
At a fixed truncation the normalized counts converge term by term.
Leibniz's series then squeezes the complementary density to π/4.
-/

public section

namespace PrimeGeometry.Layers

open Finset Filter Topology

private noncomputable def row (k q : ℕ) : ℝ :=
  ∑ i ∈ range k, if 2*i+1 ≤ q then (-1:ℝ)^i else 0

private noncomputable def missed (q : ℕ) : ℝ :=
  if q % 4 = 3 ∨ q % 4 = 0 then 0 else 1

private lemma even_row (k q : ℕ) :
    row (2*k) q = if q ≤ 4*k then missed q else 0 := by
  induction k with
  | zero =>
    unfold missed
    simp [row]
    omega
  | succ k ih =>
    unfold row at *
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, pow_succ, pow_mul]
    norm_num
    unfold missed
    split_ifs <;> first | omega | norm_num

-- Every completed pair covers two consecutive residues. One more term
-- covers every remaining quotient, giving the upper bound.
private lemma row_bounds (k q : ℕ) :
    row (2*k) q ≤ missed q ∧ missed q ≤ row (2*k+1) q := by
  have h : row (2*k+1) q = row (2*k) q + if 2*(2*k)+1 ≤ q then 1 else 0 := by
    unfold row
    rw [sum_range_succ, pow_mul]
    norm_num
  rw [h, even_row]
  unfold missed
  split_ifs <;> first | omega | norm_num

private noncomputable def prefixCount (k n : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 n, row k (n / j)

private lemma prefixCount_eq (k n : ℕ) :
    prefixCount k n = ∑ i ∈ range k, (-1:ℝ)^i * ↑(n / (2*i+1) : ℕ) := by
  unfold prefixCount row
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hs : (Ioc 0 n).filter (fun j => 2*i+1 ≤ n / j) = Ioc 0 (n / (2*i+1)) := by
    ext j
    simp only [mem_filter, mem_Ioc]
    by_cases hj : 0 < j
    · rw [Nat.le_div_iff_mul_le hj, Nat.mul_comm (2*i+1),
        ← Nat.le_div_iff_mul_le (by omega : 0 < 2*i+1)]
      have := Nat.div_le_self n (2*i+1)
      omega
    · simp [hj]
  rw [← sum_filter, hs, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_comm]

private lemma floor_ratio (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (↑(n / d) : ℝ) / n) atTop (𝓝 (1 / (d:ℝ))) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have h : Tendsto (fun n : ℕ => (n : ℝ) / d) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hp
  have ht := (tendsto_nat_floor_div_atTop.comp h).div_const (d : ℝ)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, Nat.floor_div_eq_div]
  field_simp

private lemma prefix_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => prefixCount k n / n) atTop
      (𝓝 (∑ i ∈ range k, (-1:ℝ)^i / (2*i + 1))) := by
  simp_rw [prefixCount_eq, Finset.sum_div, mul_div_assoc]
  refine tendsto_finsetSum _ fun i _ => ?_
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, ← mul_div_assoc, mul_one]
    using (floor_ratio (2*i+1) (by omega)).const_mul ((-1:ℝ)^i)

private lemma missed_ratio :
    Tendsto (fun n : ℕ => (∑ j ∈ Ioc 0 n, missed (n/j)) / n)
      atTop (𝓝 (Real.pi/4)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp Real.tendsto_sum_pi_div_four).1 a ha)
    have h := (tendsto_order.mp (prefix_ratio (2*K))).1 a (hK _ (by omega))
    filter_upwards [h] with n hn
    exact hn.trans_le (div_le_div_of_nonneg_right
      (sum_le_sum (fun j _ => (row_bounds K (n/j)).1)) (by positivity))
  · intro a ha
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp Real.tendsto_sum_pi_div_four).2 a ha)
    have h := (tendsto_order.mp (prefix_ratio (2*K+1))).2 a (hK _ (by omega))
    filter_upwards [h] with n hn
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (sum_le_sum (fun j _ => (row_bounds K (n/j)).2)) (by positivity)) hn

/-- The rows with quotient congruent to 3 or 0 modulo four have density 1 − π/4. -/
theorem pair_support_density :
    Tendsto (fun n : ℕ =>
      (((Ioc 0 n).filter (fun j => (n/j)%4 = 3 ∨ (n/j)%4 = 0)).card : ℝ) / n)
      atTop (𝓝 (1 - Real.pi/4)) := by
  refine (tendsto_const_nhds.sub missed_ratio).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hsum : (∑ j ∈ Ioc 0 n, missed (n/j)) +
      (((Ioc 0 n).filter (fun j => (n/j)%4 = 3 ∨ (n/j)%4 = 0)).card : ℝ) = n := by
    rw [← sum_boole, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ Ioc 0 n, (1 : ℝ) := by
        refine sum_congr rfl fun j _ => ?_
        unfold missed
        split_ifs <;> norm_num
      _ = _ := by simp
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [eq_sub_of_add_eq' hsum, sub_div, div_self hn']

end PrimeGeometry.Layers
