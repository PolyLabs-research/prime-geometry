module

public import NestLCM

/-!
# Selecting a single band jump

The next power of two P is a large jump if P > 4a/3. Otherwise its
jump vanishes and the jump at 3P/2 survives. The chosen location
is the only nonzero jump in its band divisible by its power of two.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset ArithmeticFunction

def nestPick (a P : ℕ) := if 4*a < 3*P then P else 3*(P/2)

private theorem interior (m a p : ℕ) (hl : a < p) (hu : p < 2*a) :
    nestJump m a p = bandWeight m (p-1) - bandWeight m p := by
  have h₁ : p-1 ∈ Ico a (2*a) := mem_Ico.mpr ⟨by omega,by omega⟩
  have h₂ : p ∈ Ico a (2*a) := mem_Ico.mpr ⟨hl.le, hu⟩
  have he (q : ℕ) : (p = q+1) ↔ (q = p-1) := by omega
  simp only [nestJump, mul_sub, sum_sub_distrib, he, mul_ite, mul_one, mul_zero]
  simp [h₁,h₂]

private theorem jump_four (w : ℕ → ℝ) (p d : ℕ)
    (hp : p = 4*d) (hd : 1 ≤ d) (h5 : ¬ 5 ∣ p) :
    rowWeight w (p-1) - rowWeight w p =
      (if 3 ∣ p then w (p/3) else 0) - 3*w d := by
  have h₁ : ∑ j ∈ Ioc (p/5) ((p-1)/3), w j * (if 4*j ≤ p-1 then 2 else -1) -
      ∑ j ∈ Ioc (p/5) ((p-1)/3), w j * (if 4*j ≤ p then 2 else -1) = -3*w d := by
    rw [← sum_sub_distrib, sum_eq_single_of_mem d (mem_Ioc.mpr ⟨by omega,by omega⟩)]
    · rw [ite_eq_right (by omega : ¬4*d ≤ p-1), ite_eq_left hp.ge]
      ring
    · intro j _ hj
      have he : (4*j ≤ p-1) ↔ (4*j ≤ p) := by omega
      simp [he]
  unfold rowWeight
  rw [show (p-1)/5 = p/5 by omega]
  by_cases h3 : 3 ∣ p
  · rw [ite_eq_left h3, show p/3 = (p-1)/3+1 by omega,
      sum_Ioc_succ_top (by omega : p/5 ≤ (p-1)/3),
      ite_eq_right (by omega : ¬4*((p-1)/3+1) ≤ p)]
    linarith
  · rw [ite_eq_right h3,show p/3 = (p-1)/3 by omega, h₁]
    ring

theorem nest_rem_pow (t : ℕ) (ht : 1 ≤ t) :
    removalWeight (2^t) = (↑(2^t : ℕ) : ℝ)/2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have h := removalWeight_odd_part 1 (n+1) odd_one
  simp only [mul_one, Nat.add_sub_cancel] at h
  rw [h]
  simp [pow_succ]

private theorem rem_three (t : ℕ) (ht : 1 ≤ t) :
    removalWeight (3*2^t) = -(↑(2^t : ℕ) : ℝ)/2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [mul_comm, removalWeight_odd_part 3 _ (by decide), moebius_apply_prime Nat.prime_three]
  simp [pow_succ]
  ring

private theorem unique_pow (a p : ℕ) (hl : a < p) (hu : p < 2*a) :
    ∀ q ∈ Icc a (2*a), p ∣ q → q = p := by
  rintro q hq ⟨n,rfl⟩
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
  have hn : n = 1 := by
    by_contra h
    rcases show n = 0 ∨ 2 ≤ n by omega with h0|h2
    · simp [h0] at h₁; omega
    · have := Nat.mul_le_mul_left p h2
      omega
  rw [hn,mul_one]

private theorem unique_three (a t : ℕ) (hl : t < a) (hu : a < 2*t) :
    ∀ q ∈ Icc a (2*a), t ∣ q → q ≠ 3*t → q = 2*t := by
  rintro q hq ⟨n,rfl⟩ hn
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
  have he : n = 2 := by
    by_contra h
    rcases show n ≤ 1 ∨ n = 3 ∨ 4 ≤ n by omega with h1|h3|h4
    · have := Nat.mul_le_mul_left t h1
      omega
    · rw [h3,mul_comm] at hn; contradiction
    · have := Nat.mul_le_mul_left t h4
      omega
  rw [he,mul_comm]

private theorem select_strict (m a b : ℕ) (ha : a = 15 * overlapLevel m)
    (h : ¬4*a < 3*2^(b+1)) : 3*2^b < 2*a := by
  have hh : ¬ 5 ∣ 2^b :=
    fun hd => (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow hd)
  rw [pow_succ] at h
  omega

/-- Exact jump sizes, including the vanishing jump that would
otherwise contribute in the second case. -/
theorem nest_pick_jump (m a b : ℕ) (ha : a = 15 * overlapLevel m)
    (hl : 2^b < a) (hu : a < 2^(b+1)) :
    let P := 2^(b+1)
    if 4*a < 3*P then nestJump m a P = 3*(P:ℝ)/8
    else nestJump m a P = 0 ∧ nestJump m a (3*2^b) = -7*(P:ℝ)/16 := by
  have hL : 1 ≤ overlapLevel m := by unfold overlapLevel; omega
  have hb : 3 ≤ b := by
    by_contra! h
    have h' : 2^(b+1) ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h₀ : 2^b = 4*2^(b-2) := by
    calc
      _ = 2^((b-2)+2) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [pow_add, mul_comm]; rfl
  have h₁ : 2^(b+1) = 4*2^(b-1) := by
    calc
      _ = 2^((b-1)+2) := by rw [show b-1+2 = b+1 by omega]
      _ = _ := by rw [pow_add, mul_comm]; rfl
  have h₂ : 2^(b+1) = 2*2^b := pow_succ' _ _
  have h₃ : ¬ 3 ∣ 2^(b+1) :=
    fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  have h₅ (j : ℕ) : ¬ 5 ∣ 2^j :=
    fun hd => (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow hd)
  have hK : 3*overlapCut m + 3 = a := by unfold overlapCut; omega
  dsimp only
  rw [interior m a _ hu (by omega)]
  split
  · rw [bandWeight_power _ _ _ _ h₁ (dvd_refl _) (by omega) (by omega),
      nest_rem_pow _ (by omega), h₁]
    push_cast
    ring
  · rename_i hh
    have hh' := select_strict m a b ha hh
    have h5' : ¬ 5 ∣ 3*2^b :=
      fun hd => h₅ b ((Nat.prime_five.dvd_mul.mp hd).resolve_left (by decide))
    constructor
    · obtain ⟨_,_,hw⟩ := depthWeight_bound
      unfold bandWeight
      rw [jump_four _ _ _ h₁ (by omega) (h₅ _), ite_eq_right h₃,
        (hw (overlapCut m) (by omega)).2.1 (2^(b-1)) (by omega) (by omega)]
      ring
    · rw [interior m a _ (by omega) hh']
      unfold bandWeight
      rw [jump_four _ _ (3*2^(b-2)) (by omega) (by omega) h5',
        ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by decide : 0 < 3),
        depthWeight_window _ (2^b) (by omega) (by omega),
        depthWeight_window _ (3*2^(b-2)) (by omega) (by omega),
        nest_rem_pow _ (by omega), rem_three _ (by omega), h₂, h₀]
      push_cast
      ring

/-- At the selected location, all other band jumps with at least
the same power of two vanish. -/
theorem nest_select (m a b : ℕ) (ha : a = 15 * overlapLevel m)
    (hl : 2^b < a) (hu : a < 2^(b+1)) :
    let p := nestPick a (2^(b+1))
    p ∈ Icc a (2*a) ∧ 4*a < 3*p ∧ p ≤ 3*2^(padicValNat 2 p) ∧
      (p:ℝ)/4 ≤ |nestJump m a p| ∧
      ∀ q ∈ Icc a (2*a), 2^(padicValNat 2 p) ∣ q → q ≠ p → nestJump m a q = 0 := by
  have h := nest_pick_jump m a b ha hl hu
  have h₂ : 2^(b+1) = 2*2^b := pow_succ' _ _
  dsimp only [nestPick] at h ⊢
  by_cases hh : 4*a < 3*2^(b+1)
  · rw [ite_eq_left hh] at h ⊢
    rw [padicValNat.prime_pow, h]
    refine ⟨mem_Icc.mpr ⟨hu.le,by omega⟩, hh, by omega, ?_, ?_⟩
    · rw [abs_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) (2^(b+1))]
    · intro q hq hd hn
      exact (hn (unique_pow _ _ hu (by omega) q hq hd)).elim
  · rw [ite_eq_right hh] at h ⊢
    have h' := select_strict m a b ha hh
    have hv : padicValNat 2 (3*2^b) = b := by
      rw [mul_comm, padicValNat.mul (by positivity) (by decide : (3:ℕ) ≠ 0),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3),
        Nat.add_zero]
    rw [show 2^(b+1)/2 = 2^b by omega, hv, h.2]
    refine ⟨mem_Icc.mpr ⟨by omega,h'.le⟩, by omega, le_rfl, ?_, ?_⟩
    · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (by norm_num)), h₂]
      push_cast
      linarith [show (0:ℝ) ≤ 2^b by positivity]
    · intro q hq hd hn
      rw [unique_three _ _ hl (by omega) q hq hd hn, ← h₂]
      exact h.1

end PrimeGeometry.Layers
