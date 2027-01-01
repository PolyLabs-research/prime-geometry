module

public import MixTranslate

/-!
# What changes at a quotient boundary?

Only multiples of a block width carry its signed jump. A shift by x
crosses the boundaries in (t,t+x]. Turning the two sums around reads
the prime error on the strips of rows which cross each boundary.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Filter Real

private theorem parity_prefix (u n : ℕ) (hu : 1 ≤ u) :
    (∑ y ∈ Ioc 0 n, dilatedSign u y) = (↑(n/u % 2) : ℝ) := by
  have he : ∑ y ∈ Ioc 0 n, dilatedSign u y = ∑ j ∈ range n, dilatedSign u (j+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_Ioc_succ_top (Nat.zero_le _), sum_range_succ, ih]
  have h := alt_at_multiple (fun _ => (1:ℝ)) n u hu
  simp only [mul_one, alt, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero] at h
  rw [he, h, sub_eq_iff_eq_add]
  exact_mod_cast (Nat.mod_add_div (n/u) 2).symm

/-- Consecutive multiples of u carry opposite jumps. -/
theorem parityGap_step (u v t : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    parityGap u v (t+1) - parityGap u v t =
      dilatedSign u (t+1) - dilatedSign v (t+1) := by
  unfold parityGap
  simp only [← parity_prefix u _ hu, ← parity_prefix v _ hv,
    sum_Ioc_succ_top (Nat.zero_le _)]
  ring

/-- The net jump of both sources at a positive boundary y. -/
noncomputable def boundaryWeight (m a r d e y : ℕ) : ℝ :=
  -(∑ q ∈ Ico a (2*a), bandWeight m q * ∑ i ∈ Ioc 0 r,
    removalWeight i * (dilatedSign (q*i) y - dilatedSign ((q+1)*i) y)) +
  removalWeight d * removalWeight (5 * overlapLevel m) *
    (dilatedSign (a*e) y - dilatedSign (a*d) y)

theorem combinedWave_step (m a r d e t : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (he : d < e) :
    combinedWave m a r d e (t+1) - combinedWave m a r d e t = boundaryWeight m a r d e (t+1) := by
  unfold combinedWave oldWave copyWave boundaryWeight
  rw [add_sub_add_comm, ← mul_sub, parityGap_step _ _ _ (Nat.mul_pos ha (hd.trans he.le))
    (Nat.mul_pos ha hd), ← neg_sub', ← sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun q hq => ?_
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' := (mem_Ioc.mp hi).1
  rw [← mul_sub, parityGap_step _ _ _ (Nat.mul_pos (ha.trans (mem_Ico.mp hq).1) hi')
    (Nat.mul_pos (Nat.succ_pos _) hi')]

theorem combinedWave_crossings (m a r d e t x : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (he : d < e) :
    combinedWave m a r d e (t+x) - combinedWave m a r d e t =
      ∑ y ∈ Ioc t (t+x), boundaryWeight m a r d e y := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.add_succ, sum_Ioc_succ_top (Nat.le_add_right _ _), ← ih,
      ← combinedWave_step m a r d e _ ha hd he]
    ring

private theorem crossing_rows (n b x y : ℕ) (hb : 1 ≤ b) (hy : b < y) :
    (Ioc 0 (n/b)).filter (fun j => y ∈ Ioc (n/j) (n/j+x)) =
      Ioc (n/y) (n / max b (y-x)) := by
  ext j
  simp only [mem_filter, mem_Ioc]
  by_cases hj : 0 < j
  · have h (k : ℕ) (hk : 1 ≤ k) : j ≤ n/k ↔ k ≤ n/j := by
      rw [Nat.le_div_iff_mul_le hk, Nat.le_div_iff_mul_le hj, Nat.mul_comm]
    have h₁ := h b hb
    have h₂ := h y (by omega)
    have h₃ := h (max b (y-x)) (by omega)
    omega
  · simp [show j = 0 by omega]

/-- The rows crossing y read one interval of the prime error, clipped
at the top of the original row domain. -/
noncomputable def boundaryReading (m a r d e : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ y ∈ Ioc (a*e) (m^2+x), boundaryWeight m a r d e y *
    (f (m^2 / max (a*e) (y-x)) - f (m^2 / y))

theorem translateReading_sub (m a r d e x : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (he : d < e) (f : ℕ → ℝ) :
    translateReading m a r d e f x - translateReading m a r d e f 0 =
      boundaryReading m a r d e f x := by
  have hb := Nat.mul_pos ha (hd.trans he.le)
  unfold translateReading boundaryReading
  rw [← sum_sub_distrib]
  calc
    _ = ∑ j ∈ Ioc 0 (m^2/(a*e)), ∑ y ∈ Ioc (a*e) (m^2+x),
          if y ∈ Ioc (m^2/j) (m^2/j+x) then
            boundaryWeight m a r d e y * (f j - f (j-1)) else 0 := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hj₀,hj₁⟩ := mem_Ioc.mp hj
      have hl : a*e ≤ m^2/j := by
        rw [Nat.le_div_iff_mul_le hj₀, Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hb).mp hj₁
      have hs := Nat.div_le_self (m^2) j
      have hf : (Ioc (a*e) (m^2+x)).filter (fun y => y ∈ Ioc (m^2/j) (m^2/j+x)) =
          Ioc (m^2/j) (m^2/j+x) := by
        ext y
        simp only [mem_filter, mem_Ioc]
        omega
      rw [Nat.add_zero, ← sub_mul, combinedWave_crossings m a r d e _ _ ha hd he,
        sum_mul, ← sum_filter, hf]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      have hy' := (mem_Ioc.mp hy).1
      rw [← sum_filter, crossing_rows _ _ _ _ hb hy', ← mul_sum]
      congr 1
      have hs : m^2/y ≤ m^2 / max (a*e) (y-x) :=
        Nat.div_le_div_left (by omega) (by omega)
      generalize m^2 / max (a*e) (y-x) = k at hs ⊢
      induction k, hs using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [sum_Ioc_succ_top hk, ih, Nat.add_sub_cancel]
        ring

/-- The first group is controlled by one signed sum over crossed strips.
The shift is determined by the first reversal of the relocated reading. -/
theorem shiftedBand_boundary_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let a := 15 * overlapLevel m
      let r := shiftDepth m a
      ∃ d e x : ℕ, FrontPair r d e ∧ a*e ≤ (a+1)*d ∧ e ≤ 2*r ∧
        x ≤ shiftRadius a r ∧ FirstReversal (translateReading m a r d e thetaError) x ∧
        |shiftedBand m a r thetaError| ≤ ε * (m * log (m:ℝ)^2) +
          |boundaryReading m a r d e thetaError x| := by
  filter_upwards [shiftedBand_first_reversal ε hε] with m hm
  obtain ⟨d,e,x,hp,hw,hg,hx,hr,hb⟩ := hm
  have ha : 1 ≤ 15 * overlapLevel m := by unfold overlapLevel; omega
  refine ⟨d,e,x,hp,hw,hg,hx,hr,?_⟩
  rw [← translateReading_sub _ _ _ _ _ _ ha ((Nat.zero_le _).trans_lt hp.1) hp.2.1]
  exact hb

end PrimeGeometry.Layers
