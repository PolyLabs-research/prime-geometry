module

public import StripLoss

/-!
# Paired quotient bands

Group the increments by their integer quotient. The band at 4r has
positive sign and its neighbour at 4r−1 has negative sign. Telescoping
inside each band leaves three samples of the staircase error.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- Keep the rows with quotient 0 or 3 modulo 4, with opposite signs. -/
noncomputable def pairedRows (n : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 n, if (n/j)%4 = 0 then stairError j - stairError (j-1)
    else if (n/j)%4 = 3 then -(stairError j - stairError (j-1)) else 0

private theorem telescope_Ioc {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Ioc a b, (stairError j - stairError (j-1)) = stairError b - stairError a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ioc_succ_top hab, ih, Nat.add_sub_cancel]
    ring

private theorem quotient_le_iff {n j d : ℕ} (hj : 0 < j) (hd : 0 < d) :
    d ≤ n / j ↔ j ≤ n / d := by
  rw [Nat.le_div_iff_mul_le hj, Nat.le_div_iff_mul_le hd, Nat.mul_comm]

/-- All rows of a fixed positive quotient form a single interval. -/
theorem stairError_band (n : ℕ) {d : ℕ} (hd : 0 < d) :
    ∑ j ∈ Ioc 0 n, (if n/j = d then stairError j - stairError (j-1) else 0) =
      stairError (n/d) - stairError (n/(d+1)) := by
  have hset : (Ioc 0 n).filter (fun j => n/j = d) = Ioc (n/(d+1)) (n/d) := by
    ext j
    rw [mem_filter, mem_Ioc, mem_Ioc]
    by_cases hj : 0 < j
    · have h₀ := quotient_le_iff (n := n) hj hd
      have h₁ := quotient_le_iff (n := n) hj (by omega : 0 < d+1)
      have h₂ := Nat.div_le_self n d
      omega
    · simp [show j = 0 by omega]
  rw [← sum_filter, hset, telescope_Ioc (Nat.div_le_div_left (by omega) hd)]

private theorem paired_coefficient {q n : ℕ} (hq : 0 < q) (hn : q ≤ n) (x : ℝ) :
    (∑ r ∈ Ioc 0 n, ((if q = 4*r then x else 0) - (if q = 4*r-1 then x else 0))) =
      if q%4 = 0 then x else if q%4 = 3 then -x else 0 := by
  by_cases h : 3 ≤ q
  · have hr : (q+1)/4 ∈ Ioc 0 n := mem_Ioc.mpr (by omega)
    rw [sum_eq_single_of_mem _ hr]
    · split_ifs <;> first | omega | ring
    · intro r _ hne
      rw [ite_eq_right (by omega : q ≠ 4*r), ite_eq_right (by omega : q ≠ 4*r-1), sub_self]
  · rw [ite_eq_right (by omega : q%4 ≠ 0), ite_eq_right (by omega : q%4 ≠ 3)]
    refine sum_eq_zero fun r hr => ?_
    have := (mem_Ioc.mp hr).1
    rw [ite_eq_right (by omega : q ≠ 4*r), ite_eq_right (by omega : q ≠ 4*r-1), sub_self]

/-- Pairing adjacent bands produces a second difference at each multiple of four. -/
theorem pairedRows_eq (n : ℕ) :
    pairedRows n = ∑ r ∈ Ioc 0 n, (2 * stairError (n/(4*r)) -
      stairError (n/(4*r-1)) - stairError (n/(4*r+1))) := by
  calc
    pairedRows n = ∑ j ∈ Ioc 0 n, ∑ r ∈ Ioc 0 n,
        ((if n/j = 4*r then stairError j - stairError (j-1) else 0) -
          (if n/j = 4*r-1 then stairError j - stairError (j-1) else 0)) := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hj₀,hj₁⟩ := mem_Ioc.mp hj
      exact (paired_coefficient (Nat.div_pos hj₁ hj₀) (Nat.div_le_self n j) _).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun r hr => ?_
      have := (mem_Ioc.mp hr).1
      rw [sum_sub_distrib, stairError_band n (by omega : 0 < 4*r),
        stairError_band n (by omega : 0 < 4*r-1), show 4*r-1+1 = 4*r by omega]
      ring

end PrimeGeometry.Layers
