module

public import VonKoch
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sampling the first comparison at square heights

The three floor quotients advance at most one row at each step.
A logarithmic bound on the size of a row therefore controls the whole
gap between two successive squares.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Filter Asymptotics

/-- Twice the lower interval's centred growth minus that of the upper interval. -/
noncomputable def tilted (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  3*f (N/4) - 2*f (N/5) - f (N/3)

def FirstSquareBound (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
    |tilted f (m^2)| ≤ C * (m * log (m:ℝ)^2)

/-- A floor quotient either stays put or advances one step. -/
private theorem quotient_step {f : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ n : ℕ, |f (n+1) - f n| ≤ K * (log ((n:ℝ)+1)+1))
    (n d : ℕ) (hd : 1 ≤ d) :
    |f ((n+1)/d) - f (n/d)| ≤ K * (log ((n:ℝ)+1)+1) := by
  have hlo : n/d ≤ (n+1)/d := Nat.div_le_div_right (Nat.le_succ n)
  have hhi : (n+1)/d ≤ n/d+1 := by
    have ht := Nat.div_le_div_right (Nat.add_le_add_left hd n) (c := d)
    rwa [Nat.add_div_right _ hd] at ht
  rcases (show (n+1)/d = n/d ∨ (n+1)/d = n/d+1 by omega) with he | he
  · rw [he, sub_self, abs_zero]
    have := log_nonneg (show (1:ℝ) ≤ (n:ℝ)+1 by simp)
    positivity
  · rw [he]
    refine (hs _).trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hK)
    exact log_le_log (by positivity) (by gcongr; exact Nat.div_le_self n d)

theorem tilted_step {f : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ n : ℕ, |f (n+1) - f n| ≤ K * (log ((n:ℝ)+1)+1)) (n : ℕ) :
    |tilted f (n+1) - tilted f n| ≤ 6*K * (log ((n:ℝ)+1)+1) := by
  unfold tilted
  have ha := abs_le.mp (quotient_step hK hs n 5 (by decide))
  have hb := abs_le.mp (quotient_step hK hs n 4 (by decide))
  have hc := abs_le.mp (quotient_step hK hs n 3 (by decide))
  rw [abs_le]
  constructor <;> linarith only [ha, hb, hc]

private theorem log_step_interval {g : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ n : ℕ, |g (n+1) - g n| ≤ K * (log ((n:ℝ)+1)+1))
    {a b : ℕ} (hab : a ≤ b) :
    |g b - g a| ≤ K * (log (b:ℝ)+1) * ((b:ℝ)-a) := by
  suffices ∀ j : ℕ, a ≤ j → j ≤ b →
      |g j - g a| ≤ K * (log (b:ℝ)+1) * ((j:ℝ)-a) from this b hab le_rfl
  intro j haj
  induction j, haj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    intro hu
    have hle : (j:ℝ)+1 ≤ b := by exact_mod_cast hu
    have ht := (hs j).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (log_le_log (by positivity) hle) 1) hK)
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [abs_sub_le (g (j+1)) (g j) (g a), ht, ih (by omega)]

/-- Interpolate from any preceding samples at distance at most 2√n. -/
private theorem tilted_dense {f : ℕ → ℝ}
    (hs : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |f (n+1) - f n| ≤ K * (log ((n:ℝ)+1)+1))
    {C : ℝ} (h : ∀ n : ℕ, 8 ≤ n → ∃ a : ℕ, a ≤ n ∧
      (n:ℝ) - a ≤ 2*√(n:ℝ) ∧ |tilted f a| ≤ C * weight n) :
    ScaleBound (tilted f) := by
  obtain ⟨K,hK,hstep⟩ := hs
  apply (scaleBound_iff_isBigO _).mpr
  refine IsBigO.of_bound (C + 24*K) ?_
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ √(n : ℝ) * log (n : ℝ)^2)]
  obtain ⟨a,ha,hd,hb⟩ := h n hn
  have hl₁ : 1 ≤ log (n:ℝ) := by
    have hl : (2:ℝ)^2 ≤ n := by exact_mod_cast (show 2^2 ≤ n by omega)
    have h₂ := log_le_log (by norm_num) hl
    rw [log_pow, Nat.cast_ofNat] at h₂
    linarith [log_two_gt_d9]
  have hlog : log (n:ℝ) + 1 ≤ 2 * log (n:ℝ)^2 := by nlinarith
  have hj := log_step_interval (show 0 ≤ 6*K by positivity) (tilted_step hK hstep) ha
  have h₀ : 0 ≤ (n:ℝ) - a := sub_nonneg.mpr (by exact_mod_cast ha)
  calc
    _ ≤ |tilted f n - tilted f a| + |tilted f a| := by
      linarith only [abs_sub_abs_le_abs_sub (tilted f n) (tilted f a)]
    _ ≤ 6*K * (log (n:ℝ)+1) * ((n:ℝ) - a) + C * weight n := add_le_add hj hb
    _ ≤ 6*K * (2 * log (n:ℝ)^2) * (2*√(n:ℝ)) + C * weight n := by gcongr
    _ = _ := by unfold weight; ring

/-- The preceding square is always close enough to recover the full bound. -/
theorem tilted_sampling (f : ℕ → ℝ)
    (hs : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |f (n+1) - f n| ≤ K * (log ((n:ℝ)+1)+1)) :
    FirstSquareBound f ↔ ScaleBound (tilted f) := by
  constructor
  · rintro ⟨C,hC,h⟩
    apply tilted_dense hs (C := C)
    intro n hn
    let m := n.sqrt
    have hm : 2 ≤ m := Nat.le_sqrt.mpr (by omega)
    have hlo : m^2 ≤ n := Nat.sqrt_le' n
    have hms : (m:ℝ) ≤ √(n:ℝ) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hlo)
    refine ⟨m^2,hlo,?_,(h m hm).trans ?_⟩
    · have hhi : n ≤ m^2 + 2*m := by
        have ht : n < (m+1)^2 := Nat.lt_succ_sqrt' n
        nlinarith
      have hd : (n:ℝ) ≤ ↑(m^2 : ℕ) + 2*m := by exact_mod_cast hhi
      linarith
    · have hl : log (m:ℝ) ≤ log (n:ℝ) := by
        have : m ≤ n := by nlinarith
        exact log_le_log (by positivity) (by exact_mod_cast this)
      have := log_natCast_nonneg m
      unfold weight
      gcongr
  · rintro ⟨C,hC,h⟩
    refine ⟨4*C, by positivity, fun m hm => ?_⟩
    have ht := h (m^2) (by nlinarith)
    rw [Nat.cast_pow, sqrt_sq (by positivity), log_pow, Nat.cast_ofNat] at ht
    linarith

/-- Restriction to multiples of four gives the same bound. -/
theorem tilted_four_iff (f : ℕ → ℝ)
    (hs : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |f (n+1) - f n| ≤ K * (log ((n:ℝ)+1)+1)) :
    ScaleBound (tilted f) ↔ ScaleBound (fun n => tilted f (4*n)) := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨64*C, by positivity, fun n hn => ?_⟩
    have hw : weight (4*n) ≤ 64 * weight n := by
      rw [show 4*n = 2*(2*n) by omega]
      linarith only [weight_double hn, weight_double (show 2 ≤ 2*n by omega)]
    refine (h _ (by omega : 2 ≤ 4*n)).trans ?_
    change C * weight (4*n) ≤ 64*C * weight n
    linarith only [mul_le_mul_of_nonneg_left hw hC]
  · rintro ⟨C,hC,h⟩
    apply tilted_dense hs (C := C)
    intro n hn
    let m := n/4
    have hm : 2 ≤ m := by unfold m; omega
    have hlo : 4*m ≤ n := by unfold m; omega
    refine ⟨4*m,hlo,?_,(h m hm).trans ?_⟩
    · have ht : (n:ℝ) ≤ ↑(4*m : ℕ) + 3 := by
        exact_mod_cast (show n ≤ 4*m + 3 by unfold m; omega)
      have hs : (2:ℝ) ≤ √(n:ℝ) :=
        (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast (show 2^2 ≤ n by omega))
      linarith
    · have hmn : m ≤ n := by omega
      have hl := log_le_log (by positivity : 0 < (m:ℝ)) (Nat.cast_le.mpr hmn)
      have := log_natCast_nonneg m
      unfold weight
      gcongr

end PrimeGeometry.Layers
