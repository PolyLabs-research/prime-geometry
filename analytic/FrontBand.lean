module

public import FrontPair

/-!
# An interval with a single coefficient

If a(e-d) ≤ d, the whole interval before the second copy e enters
still samples band a of copy d. Its sum then uses just two endpoints.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- At quotient a*e the second copy enters, so the lower row endpoint is open. -/
noncomputable def frontReading (m a r d e : ℕ) : ℝ :=
  ∑ j ∈ Ioc (m^2/(a*e)) (m^2/(a*d)),
    shiftWeight m a r (m^2/j) * (thetaError j - thetaError (j-1))

/-- Every quotient in the indicated range sees the same weight. -/
theorem front_weight (m a r d e t : ℕ) (ha : 1 ≤ a) (hp : FrontPair r d e)
    (hg : a*e ≤ (a+1)*d) (hl : a*d ≤ t) (hu : t < a*e) (ht : t ≤ m^2) :
    shiftWeight m a r t = -(depthWeight r d * bandWeight m a) := by
  obtain ⟨hr,_,_,_,hz,hw⟩ := hp
  have hd := (Nat.le_mul_of_pos_left d ha).trans (hl.trans ht)
  have he : t / d = a := Nat.div_eq_of_lt_le hl (hu.trans_le hg)
  unfold shiftWeight
  rw [sum_eq_single_of_mem d (mem_Ioc.mpr ⟨hr,hd⟩)]
  · rw [he, ite_eq_left (mem_Ico.mpr ⟨le_rfl, by omega⟩)]
  · intro i hi hne
    have hi' := (mem_Ioc.mp hi).1
    by_cases h : i < e
    · rcases lt_or_gt_of_ne hne with h'|h'
      · rw [hz i hi' h', zero_mul]
      · rw [hw i h' h, zero_mul]
    · have hlo : t/i < a := (Nat.div_lt_iff_lt_mul (by omega : 0 < i)).mpr
        (hu.trans_le (Nat.mul_le_mul_left _ (by omega)))
      rw [ite_eq_right (fun h' => hlo.not_ge (mem_Ico.mp h').1), mul_zero]

private theorem sum_increments (f : ℕ → ℝ) (s t : ℕ) (h : s ≤ t) :
    ∑ j ∈ Ioc s t, (f j - f (j-1)) = f t - f s := by
  induction t, h using Nat.le_induction with
  | base => simp
  | succ t ht ih => rw [sum_Ioc_succ_top ht, ih, Nat.add_sub_cancel]; ring

/-- The signed reading of the interval equals a single weighted prime-log error. -/
theorem front_endpoints (m a r d e : ℕ) (ha : 1 ≤ a) (hp : FrontPair r d e)
    (hg : a*e ≤ (a+1)*d) :
    frontReading m a r d e =
      -(depthWeight r d * bandWeight m a) *
        (thetaError (m^2/(a*d)) - thetaError (m^2/(a*e))) := by
  have hd := hp.1
  have he := hp.2.1
  have hl : 0 < a*d := Nat.mul_pos ha (by omega)
  have hu : 0 < a*e := Nat.mul_pos ha (by omega)
  have hs : m^2/(a*e) ≤ m^2/(a*d) := Nat.div_le_div_left (Nat.mul_le_mul_left _ he.le) hl
  rw [frontReading, ← sum_increments thetaError _ _ hs, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
  have hj : 0 < j := (Nat.zero_le _).trans_lt h₁
  have hlo : a*d ≤ m^2/j := by
    rw [Nat.le_div_iff_mul_le hj, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hl).mp h₂
  have hhi : m^2/j < a*e := by
    rw [Nat.div_lt_iff_lt_mul hj, Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hu).mp h₁
  rw [front_weight m a r d e _ ha hp hg hlo hhi (Nat.div_le_self _ _)]

end PrimeGeometry.Layers
