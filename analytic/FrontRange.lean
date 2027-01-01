module

public import FrontSum

/-!
# The interval at the first shifted denominator

Once the cutoff is cubic, the depth at the first group lies between
4L² and 9L². Chebyshev's prime counting estimate gives enough room
for endpoint losses in an interval of length ⌊L/4⌋.
-/

public section

namespace PrimeGeometry.Layers

open Real Filter

private theorem front_prime_count :
    ∀ᶠ l : ℕ in atTop, 4 * Nat.primeCounting (4*l) + 8 ≤ l / 4 := by
  have hx : Tendsto (fun l : ℕ => (↑(4*l) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun l : ℕ => (l:ℝ)) (fun l => ?_)
      tendsto_natCast_atTop_atTop
    exact_mod_cast show l ≤ 4*l by omega
  filter_upwards [eventually_ge_atTop 64,
    hx.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one),
    (tendsto_log_atTop.comp hx).eventually (eventually_ge_atTop 512)] with l hl hp hlog
  change 512 ≤ log (↑(4*l) : ℝ) at hlog
  rw [Nat.floor_natCast] at hp
  have hpi := (le_div_iff₀ (show 0 < log (↑(4*l) : ℝ) by linarith)).mp hp
  have he : 512 * (Nat.primeCounting (4*l):ℝ) ≤ 4 * (↑(4*l) : ℝ) := by
    have h4 : log 4 + 1 ≤ 4 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
      (hpi.trans (mul_le_mul_of_nonneg_right h4 (by positivity)))
  have hi : 512 * Nat.primeCounting (4*l) ≤ 4 * (4*l) := by exact_mod_cast he
  omega

private theorem front_depth (l k : ℕ) (hl : 1 ≤ l) (hlo : 4*l ≤ k) (hhi : k ≤ 5*l) :
    4*l^2 ≤ k^3 / (15*l) ∧ k^3 / (15*l) ≤ 9*l^2 := by
  constructor
  · rw [Nat.le_div_iff_mul_le (by positivity)]
    exact le_trans (by nlinarith [Nat.zero_le (l^3)]) (Nat.pow_le_pow_left hlo 3)
  · apply Nat.div_le_of_le_mul
    exact le_trans (Nat.pow_le_pow_left hhi 3) (by nlinarith [Nat.zero_le (l^3)])

/-- The first shifted group eventually admits an interval of length
⌊L/4⌋, with all of its members at most (4L)². -/
theorem front_range : ∀ᶠ m : ℕ in atTop,
    15 * overlapLevel m < shiftLimit m ∧
    4 * Nat.primeCounting (4 * overlapLevel m) + 8 ≤ overlapLevel m / 4 ∧
    shiftDepth m (15 * overlapLevel m) + overlapLevel m / 4 ≤ (4 * overlapLevel m)^2 ∧
    15 * overlapLevel m * (overlapLevel m / 4) ≤ shiftDepth m (15 * overlapLevel m) := by
  have hl : Tendsto overlapLevel atTop atTop := by
    have h : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    apply tendsto_atTop.2
    intro n
    filter_upwards [h.eventually (eventually_ge_atTop (n:ℝ))] with m hm
    exact_mod_cast hm.trans (show log (m:ℝ) ≤ (overlapLevel m:ℝ) by
      simpa [overlapLevel] using (Nat.lt_floor_add_one (log (m:ℝ))).le)
  filter_upwards [shiftLimit_eventually, hl.eventually front_prime_count] with m hc hp
  have hl1 : 1 ≤ overlapLevel m := Nat.succ_pos _
  have hlo : 4 * overlapLevel m ≤ overlapCut m := by unfold overlapCut; omega
  have hhi : overlapCut m ≤ 5 * overlapLevel m := Nat.sub_le _ _
  have hs : overlapLevel m ≤ (overlapLevel m)^2 := Nat.le_self_pow (by decide) _
  obtain ⟨hd, hu⟩ := front_depth _ _ hl1 hlo hhi
  unfold shiftDepth
  rw [hc]
  refine ⟨?_, hp, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hlo 3)
    have h := pow_le_pow_right₀ hl1 (by decide : 2 ≤ 3)
    rw [mul_pow]
    omega
  · rw [mul_pow]
    omega
  · refine le_trans ?_ hd
    have hdiv := Nat.mul_div_le (overlapLevel m) 4
    nlinarith only [Nat.mul_le_mul_left (overlapLevel m) hdiv, Nat.zero_le ((overlapLevel m)^2)]

end PrimeGeometry.Layers
