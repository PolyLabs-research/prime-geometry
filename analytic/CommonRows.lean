module

public import CommonHalf

/-!
# Computing the half-period directly from the rows

In u successive shifts there is one hit at a given width u.
The initial quotient determines its sign.
-/

public section

namespace PrimeGeometry.Layers

open Finset

theorem halfRun_sign (t u : ℕ) (hu : 1 ≤ u) :
    (∑ y ∈ Ioc 0 u, dilatedSign u (t+y)) = (-1:ℝ)^(t/u) := by
  let k := u-t%u
  have ht := Nat.mod_lt t hu
  have hk : k ∈ Ioc 0 u := by rw [mem_Ioc]; unfold k; omega
  have he : t+k = u*(t/u+1) := by
    have := Nat.mod_add_div t u
    rw [Nat.mul_succ]
    unfold k
    omega
  have hd : u ∣ t+k := ⟨_,he⟩
  rw [sum_eq_single_of_mem k hk]
  · rw [dilatedSign, ite_eq_left hd, he, Nat.mul_div_cancel_left _ hu, Nat.add_sub_cancel]
  · intro y hy hn
    obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
    obtain ⟨hk₁,hk₂⟩ := mem_Ioc.mp hk
    rw [dilatedSign]
    refine ite_eq_right (fun h => ?_)
    rcases lt_or_gt_of_ne hn with h' | h'
    · have := Nat.le_of_dvd (by omega : 0 < t+k-(t+y)) (Nat.dvd_sub hd h)
      omega
    · have := Nat.le_of_dvd (by omega : 0 < t+y-(t+k)) (Nat.dvd_sub h hd)
      omega

/-- One half-period is a single alternating parity sum over prime errors. -/
theorem halfRun_rows (m a r d e u : ℕ) (ha : 1 ≤ a) (he : 1 ≤ e)
    (hu : 1 ≤ u) (hm : a*e ≤ m^2+1) :
    fullRun m a r d e u u 0 =
      mergedWidth m a r d e u * ∑ j ∈ Ioc 0 (m^2/(a*e)),
        (-1:ℝ)^(m^2/j/u) * (thetaError j - thetaError (j-1)) := by
  have h := rows_to_bands (fun t => (-1:ℝ)^(t/u)) thetaError (m^2) _ _ (Nat.mul_pos ha he) hm
  rw [Nat.div_eq_of_lt (Nat.lt_succ_self _)] at h
  simp only [fullRun, upperAtom, Nat.zero_add, h]
  rw [sum_comm]
  simp only [← sum_mul, halfRun_sign _ _ hu]

end PrimeGeometry.Layers
