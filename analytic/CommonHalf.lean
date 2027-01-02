module

public import CommonBound

/-!
# Recovering the starting value from a half-period at each width

Every width flips after its own step. Its change over that step
gives twice its centred starting value with the opposite sign.
The same finite averaging rule identifies the sum of those centred
values with the original reading.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- Accumulating a full width and another x positions leaves the
width total minus the original x positions. -/
theorem fullRun_complement (m a r d e x u : ℕ) (ha : 1 ≤ a) (he : 1 ≤ e) (hu : 1 ≤ u) :
    fullRun m a r d e (x+u) u 0 =
      fullRun m a r d e u u 0 - fullRun m a r d e x u 0 := by
  have hs : fullRun m a r d e (x+u) u 0 =
      fullRun m a r d e u u 0 + fullRun m a r d e x u u := by
    unfold fullRun
    rw [← mul_add]
    congr 1
    induction x with
    | zero => simp
    | succ x ih =>
      rw [Nat.succ_add, sum_Ioc_succ_top (Nat.zero_le _), sum_Ioc_succ_top (Nat.zero_le x),
        ih, add_assoc]
      simp only [Nat.zero_add, Nat.add_comm x u, Nat.add_assoc]
  rw [hs, sub_eq_add_neg]
  have h := fullRun_flip m a r d e x u 0 ha he hu
  rw [Nat.zero_add] at h
  rw [h]

/-- At a given width the change, centred at half its value at u. -/
noncomputable def centredRun (m a r d e u t : ℕ) : ℝ :=
  fullRun m a r d e t u 0 - fullRun m a r d e u u 0 / 2

theorem centredRun_flip (m a r d e u t : ℕ) (ha : 1 ≤ a) (he : 1 ≤ e) (hu : 1 ≤ u) :
    centredRun m a r d e u (t+u) = -centredRun m a r d e u t := by
  unfold centredRun
  rw [fullRun_complement m a r d e t u ha he hu]
  ring

theorem pairMean_constant (s : List ℕ) (c : ℝ) (t : ℕ) :
    pairMean s (fun _ => c) t = c := by
  induction s generalizing t with
  | nil => rfl
  | cons u us ih =>
    rw [pairMean, ih, ih]
    ring

/-- No choice of reversal time occurs in the half-period identity. -/
theorem halfRun_identity (m a r d e : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (hm : a*e ≤ m^2+1) :
    (∑ u ∈ Ioc 0 (2*a*r), fullRun m a r d e u u 0) =
      -2 * translateReading m a r d e thetaError 0 := by
  let U := 2*a*r
  let T := translateReading m a r d e thetaError
  let P := centredRun m a r d e
  have hz : pairMean (widthSteps U) (fun t => ∑ u ∈ Ioc 0 U, P u t) 0 = 0 := by
    rw [pairMean_sum]
    refine sum_eq_zero fun u hu => pairMean_antiperiod _ _ u _ ?_ ?_
    · simpa only [widthSteps, mem_toList] using hu
    · exact fun t => centredRun_flip _ _ _ _ _ _ t ha (hd.trans he.le) (mem_Ioc.mp hu).1
  have hs (t : ℕ) : (∑ u ∈ Ioc 0 U, P u t) =
      T t - T 0 - (∑ u ∈ Ioc 0 U, fullRun m a r d e u u 0)/2 := by
    unfold P centredRun U T
    rw [sum_sub_distrib, ← sum_div, fullRun_sum m a r d e t 0 ha hl hd he hg hm, Nat.zero_add]
  simp_rw [hs] at hz
  rw [pairMean_sub, pairMean_sub, pairMean_constant, pairMean_constant,
    show pairMean (widthSteps U) T 0 = 0 from translateReading_mean m a r d e 0 ha hd he hg thetaError] at hz
  unfold U T at hz
  linarith only [hz]

/-- The signed sum of centred width contributions is the original
reading at every offset. -/
theorem centredRun_sum (m a r d e x : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (hm : a*e ≤ m^2+1) :
    (∑ u ∈ Ioc 0 (2*a*r), centredRun m a r d e u x) =
      translateReading m a r d e thetaError x := by
  unfold centredRun
  rw [sum_sub_distrib, ← sum_div, fullRun_sum _ _ _ _ _ _ _ ha hl hd he hg hm,
    Nat.zero_add, halfRun_identity _ _ _ _ _ ha hl hd he hg hm]
  ring

/-- A pointwise test using at most 1 + floor(log₂ U) signed totals. -/
theorem halfRun_class_test (m a r d e : ℕ) (ha : 1 ≤ a) (hl : 5*overlapLevel m ≤ a)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r) (hm : a*e ≤ m^2+1) :
    let U := 2*a*r
    let g := fun u => fullRun m a r d e u u 0
    let T := translateReading m a r d e thetaError
    4 * T 0 ^ 2 ≤ (↑(Nat.log 2 U)+1) * classSquare U g := by
  intro U g T
  have h := (pow_le_pow_left₀ (abs_nonneg _)
    (groupCost_bounds U (padicValNat 2) g).1 2).trans (class_cost_sq U g)
  have hs : (∑ u ∈ Ioc 0 U, g u) = -2 * T 0 := halfRun_identity _ _ _ _ _ ha hl hd he hg hm
  rw [hs, sq_abs, mul_pow] at h
  norm_num at h
  exact h

end PrimeGeometry.Layers
