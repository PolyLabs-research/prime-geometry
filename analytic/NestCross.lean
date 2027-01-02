module

public import NestLCM
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Recovering all prime errors from an isolated class

At the first upward crossing of n, the overshoot costs O(m / log m).
A two-point reading with the smaller argument counted once and the
larger one counted twice then controls the entire running maximum.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Filter

noncomputable def nestScale (n : ℕ) := √(n:ℝ) * √(log (n:ℝ))

private theorem nest_scale_mono : Monotone nestScale := by
  intro a b hab
  by_cases ha : a = 0
  · simp [ha,nestScale]; positivity
  unfold nestScale
  gcongr

/-- A bound on a comparison with a smaller argument controls the
maximum even when the two arguments coincide. -/
theorem nest_maximum (g : ℕ → ℝ) (hg : Monotone g) (hg1 : ∀ n, 1 ≤ g n)
    {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ᶠ n : ℕ in atTop, ∃ v ≤ n,
      2 * |thetaError n| ≤ |thetaError v| + D * (nestScale n * g n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → |thetaError n| ≤ C * (nestScale n * g n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨B,hB,hb⟩ := theta_linear
  let C := D + 2*B*N
  have hc : 0 ≤ C := by unfold C; positivity
  have ht (n : ℕ) : |thetaError n| ≤ C * (1 + (nestScale n * g n)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hs : 0 ≤ (nestScale n * g n) := by
        have := hg1 n
        unfold nestScale; positivity
      by_cases hn : N ≤ n
      · obtain ⟨v,hv,he⟩ := hN n hn
        have hd := mul_le_mul_of_nonneg_right (show D ≤ C by
          unfold C; exact le_add_of_nonneg_right (by positivity)) hs
        rcases hv.eq_or_lt with rfl|hlt
        · linarith
        · have hm := mul_le_mul_of_nonneg_left
            (mul_le_mul (nest_scale_mono hv) (hg hv) (zero_le_one.trans (hg1 v))
              (by unfold nestScale; positivity)) hc
          linarith [ih v hlt]
      · have hl := mul_le_mul_of_nonneg_left
          (Nat.cast_le (α := ℝ) |>.mpr (le_of_not_ge hn)) hB
        have he : B*N ≤ C := by unfold C; linarith [show 0 ≤ B*N by positivity]
        linarith [hb n,mul_nonneg hc hs]
  refine ⟨3*C,by positivity,fun n hn => ?_⟩
  have hs : 1/2 ≤ (nestScale n * g n) := by
    refine le_trans ?_ ((nest_scale_mono hn).trans (le_mul_of_one_le_right
      (by unfold nestScale; positivity) (hg1 n)))
    unfold nestScale
    norm_num
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by norm_num),sq_sqrt (log_nonneg (by norm_num))]
    linarith [log_two_gt_d9]
  linarith [ht n,mul_le_mul_of_nonneg_left hs hc]

theorem nest_scale_RH
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → |thetaError n| ≤ C * nestScale n) :
    RiemannHypothesis := by
  obtain ⟨C,hC,h⟩ := h
  apply theta_scale_iff_RH.mp
  refine ⟨4*C, by positivity, fun n hn => ?_⟩
  have hl : 1/2 ≤ log (n:ℝ) := by
    linarith [log_two_gt_d9,log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ n by exact_mod_cast hn)]
  have hs : √(log (n:ℝ)) ≤ 2 * log (n:ℝ) := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [sq_sqrt (by linarith)]
    nlinarith
  refine (h n hn).trans ?_
  unfold nestScale
  have h' : √(log (n:ℝ)) ≤ 4 * log (n:ℝ)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ C * √(n:ℝ) by positivity)]

private theorem nest_steps (m a y : ℕ) (hay : a ≤ y) (hy : y ≤ m^2) :
    |thetaError y - thetaError a| ≤ ((y:ℝ) - a) * (2 * log (m:ℝ) + 1) := by
  induction y,hay using Nat.le_induction with
  | base => simp
  | succ y h ih =>
    have hl := log_le_log (by positivity : (0:ℝ) < (↑(y+1):ℝ))
      (Nat.cast_le (α := ℝ) |>.mpr hy)
    rw [Nat.cast_pow,log_pow] at hl
    push_cast at hl ⊢
    linarith [abs_sub_le (thetaError (y+1)) (thetaError y) (thetaError a),
      ih (by omega),theta_step y]

private theorem nest_transfer (m n b v : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (hm : m ≤ n) (hl : 1 ≤ log (m:ℝ)) (hb : 2 ≤ b)
    (hlo : log (m:ℝ)^3 ≤ b) (hhi : (b:ℝ) ≤ 10000 * log (m:ℝ)^3)
    (hs : m^2 ≤ n*b + 2*m) (hny : n ≤ m^2/b) (hv : v ≤ m^2/b)
    (he : |2 * thetaError (m^2/b) - thetaError v| * log (m:ℝ) ≤ C*m) :
    ∃ w ≤ n, 2 * |thetaError n| ≤ |thetaError w| + (C+18)*150 * nestScale n := by
  let y := m^2/b
  have hm' : 0 < m := by by_contra! hz; norm_num [show m = 0 by omega] at hl
  have hlog : 0 < log (m:ℝ) := by linarith
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast hm
  have hsq : (m:ℝ)^2 ≤ 2*(n:ℝ)*b := by
    have h : 2*m ≤ n*b := by nlinarith
    exact_mod_cast (show m^2 ≤ 2*n*b by nlinarith)
  have hsc : (m:ℝ) ≤ 150 * nestScale n * log (m:ℝ) := by
    unfold nestScale
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (log_natCast_nonneg n)]
    have hlog' := log_le_log (by positivity) hmn
    calc
      _ ≤ _ := hsq
      _ ≤ 2*(n:ℝ)*(10000 * log (m:ℝ)^3) := by gcongr
      _ = 20000 * (n:ℝ) * log (m:ℝ) * log (m:ℝ)^2 := by ring
      _ ≤ 20000 * (n:ℝ) * log (n:ℝ) * log (m:ℝ)^2 := by gcongr
      _ ≤ _ := by
        have := log_natCast_nonneg n
        nlinarith only [show 0 ≤ (n:ℝ)*log (n:ℝ)*log (m:ℝ)^2 by positivity]
  have hgap : ((y:ℝ) - n)*b ≤ 2*m := by
    rw [sub_mul,sub_le_iff_le_add]
    exact_mod_cast ((Nat.div_mul_le_self (m^2) b).trans (by omega : m^2 ≤ 2*m + n*b))
  have hstep (a : ℕ) (ha : n ≤ a) (hay : a ≤ y) :
      |thetaError a - thetaError n| * log (m:ℝ) ≤ 6 * m := by
    have h0 : 0 ≤ (y:ℝ) - n := sub_nonneg.mpr (by exact_mod_cast hny)
    have h1 : (2 * log (m:ℝ) + 1) * log (m:ℝ) ≤ 3*b := by
      nlinarith only [hlo,hl,mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (log (m:ℝ)))]
    calc
      _ ≤ (((a:ℝ)-n) * (2 * log (m:ℝ) + 1)) * log (m:ℝ) :=
        mul_le_mul_of_nonneg_right (nest_steps m n a ha
          (hay.trans (Nat.div_le_self _ _))) hlog.le
      _ ≤ (((y:ℝ)-n) * (2 * log (m:ℝ) + 1)) * log (m:ℝ) := by gcongr
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h1 h0,hgap]
  refine ⟨min v n,min_le_right _ _,?_⟩
  have hv' : |thetaError v - thetaError (min v n)| * log (m:ℝ) ≤ 6 * m := by
    rcases le_total v n with h|h
    · rw [min_eq_left h,sub_self,abs_zero,zero_mul]; positivity
    · rw [min_eq_right h]; exact hstep v h hv
  have h₁ := abs_sub_abs_le_abs_sub (thetaError n) (thetaError y)
  rw [abs_sub_comm] at h₁
  have h₂ := abs_sub_abs_le_abs_sub (2 * thetaError y) (thetaError v)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₂
  have h₃ := abs_sub_abs_le_abs_sub (thetaError v) (thetaError (min v n))
  apply le_of_mul_le_mul_right _ hlog
  change |2 * thetaError y - thetaError v| * log (m:ℝ) ≤ C*m at he
  linarith only [he, hstep y hny le_rfl, hv', mul_le_mul_of_nonneg_right h₁ hlog.le,
    mul_le_mul_of_nonneg_right h₂ hlog.le, mul_le_mul_of_nonneg_right h₃ hlog.le,
    mul_le_mul_of_nonneg_left hsc (show 0 ≤ C+18 by positivity)]

/-- A nondecreasing denominator on the cubic logarithmic scale makes
these two-point readings sufficient for the global estimate. -/
theorem nest_cross (g : ℕ → ℝ) (hg : Monotone g) (hg1 : ∀ n, 1 ≤ g n)
    (b : ℕ → ℕ) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ᶠ m : ℕ in atTop, b m ≤ b (m+1) ∧ 2 ≤ b m ∧ b m ≤ m ∧
      log (m:ℝ)^3 ≤ b m ∧ (b m:ℝ) ≤ 10000 * log (m:ℝ)^3 ∧
      ∃ v ≤ m^2/b m, |2 * thetaError (m^2/b m) - thetaError v| * log (m:ℝ) ≤ C*g m*m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 2 ≤ n → |thetaError n| ≤ D * (nestScale n * g n) := by
  apply nest_maximum g hg hg1 (D := (C+18)*150) (by positivity)
  have hl : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (hl.eventually (eventually_ge_atTop 1)))
  filter_upwards [eventually_ge_atTop (N^2+N+1)] with n hn
  have hex : ∃ m, N ≤ m ∧ n ≤ m^2/b m := by
    obtain ⟨⟨_,hb,hb',_⟩,_⟩ := hN n (by omega)
    refine ⟨n,by omega,(Nat.le_div_iff_mul_le (by omega : 0 < b n)).mpr ?_⟩
    rw [sq]; exact Nat.mul_le_mul_left _ hb'
  let m := Nat.find hex
  obtain ⟨hm,hny⟩ := Nat.find_spec hex
  change N ≤ m at hm
  change n ≤ m^2/b m at hny
  have hlt : N < m := by
    have hnm := hny.trans (Nat.div_le_self _ _)
    by_contra! hz
    rw [show m = N by omega] at hnm
    omega
  have hmn : m ≤ n := by
    obtain ⟨⟨_,hb,hb',_⟩,_⟩ := hN n (by omega)
    apply Nat.find_min' hex
    exact ⟨by omega,(Nat.le_div_iff_mul_le (by omega : 0 < b n)).mpr
      (by rw [sq]; exact Nat.mul_le_mul_left _ hb')⟩
  obtain ⟨⟨_,hb,_,hlo,hhi,v,hv,he⟩,hl'⟩ := hN m hm
  have hprev_sq : m^2 ≤ n * b m + 2*m := by
    obtain ⟨⟨hb₁,hb₂,_⟩,_⟩ := hN (m-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hb₁
    have hprev : (m-1)^2/b (m-1) < n := by
      by_contra! hx
      exact Nat.find_min hex (show m-1 < m by omega) ⟨by omega,hx⟩
    have hs := ((Nat.div_lt_iff_lt_mul (by omega : 0 < b (m-1))).mp hprev).trans_le
      (Nat.mul_le_mul_left _ hb₁)
    nlinarith [congrArg (fun z : ℕ => z^2) (Nat.sub_add_cancel (show 1 ≤ m by omega))]
  obtain ⟨w,hw,he'⟩ := nest_transfer m n (b m) v (C*g m)
    (mul_nonneg hc (zero_le_one.trans (hg1 m))) hmn hl' hb hlo hhi hprev_sq hny hv he
  refine ⟨w,hw,he'.trans (add_le_add le_rfl ?_)⟩
  have hs : 0 ≤ nestScale n := by unfold nestScale; positivity
  have hu : C*g m+18 ≤ (C+18)*g n := by
    linarith only [mul_le_mul_of_nonneg_left (hg hmn) hc,hg1 n]
  linarith only [mul_le_mul_of_nonneg_right hu hs]

end PrimeGeometry.Layers
