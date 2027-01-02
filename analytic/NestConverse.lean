module

public import NestCross
public import NestHeight
public import NestIsolate
public import NestSelect

/-!
# One selected class detects the global prime error

The largest admissible power of two in the rows and a selected
jump in the band isolate a single width at every large height.
The corresponding uniform estimate implies RH, conditionally.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Real Filter Finset

def nestBandPoint (a : ℕ) := nestPick a (2^(Nat.log 2 a+1))

def nestWidth (a r : ℕ) := nestBandPoint a * 2^(Nat.log 2 r)

noncomputable def nestOne (m _d e : ℕ) : ℝ :=
  let a := 15*overlapLevel m
  let u := nestWidth a (shiftDepth m a)
  log (m:ℝ)^3 * |classEndpoint m (a*e) u|

theorem nest_width_mono {a a' r r' : ℕ} (ha : a ≤ a') (hr : r ≤ r') :
    nestWidth a r ≤ nestWidth a' r' := by
  unfold nestWidth
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by decide) (Nat.log_mono_right hr))
  have h := Nat.log_mono_right (b := 2) ha
  unfold nestBandPoint nestPick
  rcases h.eq_or_lt with he|hlt
  · rw [he]; split <;> split <;> omega
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hlt
    rw [pow_succ 2 (Nat.log 2 a')]
    split <;> split <;> omega

noncomputable def nestTail (m a r d e j T : ℕ) : ℝ :=
  ∑ k ∈ (Ioc 0 (2*a*r)).image (padicValNat 2),
    |nestTerminal m a r d e j T k (fun b => thetaError (m^2/b))|

/-- The location, one-class lower bound, and scale of the selected width. -/
theorem nest_selected (m a r d e : ℕ) (ha : a = 15*overlapLevel m)
    (hr : r = shiftDepth m a) (hde : FrontPair r d e)
    (he : e ≤ r + overlapLevel m / 4) (hl : 4*overlapLevel m^2 ≤ r)
    (hu : r ≤ 9*overlapLevel m^2) (hL : 100 ≤ overlapLevel m)
    (hlog : log (m:ℝ) ≤ (overlapLevel m:ℝ)) :
    let u := nestWidth a r
    a*e ≤ 2*u ∧ u ≤ 2*a*r ∧ a*e ≤ 2*a*r ∧
    8*overlapLevel m^3 ≤ min (a*e) u ∧ 2*a*r ≤ 270*overlapLevel m^3 ∧
    nestOne m d e ≤ endpointCost m d e ∧
    ∀ j T, j ≤ Nat.log 2 r → j ≤ T → a*e ≤ 2^T → a*e ≤ (a+1)*d →
      nestOne m d e ≤ nestTail m a r d e j T := by
  let l := overlapLevel m
  let p := nestBandPoint a
  let t := Nat.log 2 r
  let i := 2^t
  intro u
  have ha' : 0 < a := by omega
  have h₀ : 2^(Nat.log 2 a) < a := by
    refine (Nat.pow_log_le_self 2 ha'.ne').lt_of_ne ?_
    intro h
    have h5 : 5 ∣ 2^(Nat.log 2 a) := by rw [h,ha]; omega
    exact (by decide : ¬ 5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5)
  obtain ⟨hp,hp',hpow,hjump,huniq⟩ := nest_select m a _ ha h₀
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a)
  change p ∈ Icc a (2*a) at hp
  change 4*a < 3*p at hp'
  change p ≤ 3*2^(padicValNat 2 p) at hpow
  change (p:ℝ)/4 ≤ |nestJump m a p| at hjump
  have hrl : 4*l ≤ r := by change 4*l^2 ≤ r at hl; nlinarith
  have hr2 : 2 ≤ r := by unfold l at hrl; omega
  have ht : 1 ≤ t := Nat.log_pos (by decide) hr2
  have hi : i ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hi' : r < 2*i := by
    unfold i t
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) r
  have hg : e ≤ 2*r := by unfold l at hrl; omega
  have hf : 2*(a*r) < 3*u := by
    change 2*(a*r) < 3*(p*i)
    nlinarith only [Nat.mul_lt_mul_of_pos_left hi' ha', Nat.mul_lt_mul_of_pos_right hp'
      (show 0 < i by omega)]
  have hbig : 2*a*r < 15*(2^(padicValNat 2 p)*i) := by
    change 2*(a*r) < 3*(p*i) at hf
    nlinarith only [hf,Nat.mul_le_mul_right i hpow]
  have hlo : 60*l^3 ≤ a*r := by
    change a = 15*l at ha
    change 4*l^2 ≤ r at hl
    rw [ha]
    nlinarith only [Nat.mul_le_mul_left l hl]
  have hlow : 8*l^3 ≤ min (a*e) u := by
    have := Nat.mul_le_mul_left a (show r ≤ e by have := hde.1; have := hde.2.1; omega)
    omega
  have hed := hde.2.1
  have hd := hde.1
  refine ⟨?_,Nat.mul_le_mul (mem_Icc.mp hp).2 hi,?_,hlow,?_,?_⟩
  · have h₁ : 3*e ≤ 4*r := by unfold l at hrl; omega
    nlinarith only [Nat.mul_le_mul_left a h₁,hf]
  · nlinarith only [Nat.mul_le_mul_left a hg]
  · rw [ha]; nlinarith only [Nat.mul_le_mul_left (overlapLevel m) hu]
  · have hx := nest_isolate m a r d e p i _ t ha hr (by omega) hed hg hp rfl rfl hi hi'
      huniq hbig
    rw [show removalWeight i = (i:ℝ)/2 from nest_rem_pow t ht,abs_mul,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)/2)] at hx
    have hw : 8*(l:ℝ)^3 ≤ (p:ℝ)*i := by
      exact_mod_cast (show 8*l^3 ≤ p*i from hlow.trans (min_le_right _ _))
    have hh : log (m:ℝ)^3 ≤ |nestJump m a p| * ((i:ℝ)/2) := by
      refine (pow_le_pow_left₀ (log_natCast_nonneg _) hlog 3).trans ?_
      change (l:ℝ)^3 ≤ _
      linarith only [hw,mul_le_mul_of_nonneg_right hjump (Nat.cast_nonneg (α := ℝ) i)]
    dsimp only [nestOne]
    rw [← ha,← hr]
    have hle := mul_le_mul_of_nonneg_right hh (abs_nonneg (classEndpoint m (a*e) (p*i)))
    refine ⟨hle.trans hx,?_⟩
    intro j T hj hjt ht' hgap
    obtain ⟨hmem,hval⟩ := nest_isolate_eq m a r d e p i _ t ha (by omega) hed hg hp rfl rfl
      hi hi' huniq hbig
    rw [repeat_exact _ _ _ _ _ (Nat.mul_pos ha' (show 0 < e by omega)),
      nest_keep_class _ _ _ _ _ p _ t j T ha hde hg hgap rfl huniq hj ht' hjt] at hval
    apply hle.trans
    rw [← abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)/2), ← abs_mul, ← abs_mul,
      ← show removalWeight i = (i:ℝ)/2 from nest_rem_pow t ht,hval]
    exact single_le_sum (f := fun k =>
      |nestTerminal m a r d e j T k (fun b => thetaError (m^2/b))|) (fun _ _ => abs_nonneg _) hmem

noncomputable def nestDenom (m e : ℕ) :=
  let a := 15*overlapLevel m
  min (a*e) (nestWidth a (shiftDepth m a))

theorem nest_at_height :
    ∃ d e : ℕ → ℕ, ∀ᶠ m : ℕ in atTop,
      let a := 15*overlapLevel m
      let r := shiftDepth m a
      let b := nestDenom m (e m)
      FrontPair r (d m) (e m) ∧ nestOne m (d m) (e m) ≤ endpointCost m (d m) (e m) ∧
      b ≤ nestDenom (m+1) (e (m+1)) ∧ 2 ≤ b ∧ b ≤ a*e m ∧ a*e m ≤ m ∧
      log (m:ℝ)^3 ≤ b ∧ (b:ℝ) ≤ 10000 * log (m:ℝ)^3 ∧
      nestOne m (d m) (e m) =
        log (m:ℝ)^3 * |2 * thetaError (m^2/b) - thetaError (m^2/(a*e m))| := by
  obtain ⟨d,e,h⟩ := nest_height
  refine ⟨d,e,?_⟩
  filter_upwards [h] with m hm
  intro a r b
  obtain ⟨hf,he,hl,hu,ha,hr,he',hm',hL,hlog,hlog'⟩ := hm
  obtain ⟨hx,hy,hz,h₀,h₁,h₂,_⟩ := nest_selected m a r (d m) (e m)
    rfl rfl hf he hl hu hL hlog
  have hbs : b ≤ a*e m := min_le_left _ _
  have hb : 2 ≤ b := by
    have := Nat.pow_le_pow_left hL 3
    change 8*overlapLevel m^3 ≤ b at h₀
    omega
  refine ⟨hf,h₂,min_le_min (Nat.mul_le_mul ha he') (nest_width_mono ha hr),
    hb,hbs,hz.trans hm',?_,?_,?_⟩
  · refine (pow_le_pow_left₀ (log_natCast_nonneg _) hlog 3).trans ?_
    exact_mod_cast (show overlapLevel m^3 ≤ b from (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans h₀)
  · have hbound : (b:ℝ) ≤ 270*(overlapLevel m:ℝ)^3 := by
      exact_mod_cast (hbs.trans (hz.trans h₁))
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (overlapLevel m)) hlog' 3
    linarith only [hbound,ht,show 0 ≤ log (m:ℝ)^3 from pow_nonneg (log_natCast_nonneg _) _]
  · change log (m:ℝ)^3 * |classEndpoint m (a*e m) (nestWidth a r)| = _
    rcases le_total (a*e m) (nestWidth a r) with hle|hle
    · rw [classEndpoint_high _ _ _ (by omega) hle, show b = a*e m from min_eq_left hle,
        two_mul,add_sub_cancel_right]
    · rw [classEndpoint_middle _ _ _ (by omega) hle hx,show b = nestWidth a r from min_eq_right hle]

theorem nest_one_necessary (h : ClassBounded halfCost) : ClassBounded nestOne := by
  obtain ⟨C,hC,hb⟩ := class_bounded_iff.mp h
  obtain ⟨d,e,h⟩ := nest_at_height
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hb] with m hm hb'
  intro u v huv
  obtain ⟨hf,h₁,_⟩ := hm
  obtain ⟨rfl,rfl⟩ := frontPair_unique huv hf
  exact h₁.trans (hb' _ _ huv)

theorem nest_one_global (h : ClassBounded nestOne) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 2 ≤ n → |thetaError n| ≤ D * nestScale n := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨d,e,h⟩ := nest_at_height
  suffices h' : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 2 ≤ n →
      |thetaError n| ≤ D * (nestScale n * 1) by simpa using h'
  refine nest_cross (fun _ => 1) monotone_const (fun _ => le_rfl)
    (fun m => nestDenom m (e m)) C hC ?_
  filter_upwards [h,hb,eventually_ge_atTop 2] with m hm hb' hm'
  obtain ⟨hf,_,hmono,hlo,hbs,ham,hl,hu,hx⟩ := hm
  have ht := hb' _ _ hf
  rw [hx] at ht
  refine ⟨hmono,hlo,hbs.trans ham,hl,hu,m^2/(15*overlapLevel m*e m),
    Nat.div_le_div_left hbs (by omega),?_⟩
  have hp : 0 < log (m:ℝ) := log_pos (by exact_mod_cast (show 1 < m by omega))
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  linarith only [ht]

/-- The whole class bound implies the Riemann hypothesis. The premise
is open and concerns the actual primes at all sufficiently large heights. -/
theorem nest_class_RH (h : ClassBounded halfCost) : RiemannHypothesis :=
  nest_scale_RH (nest_one_global (nest_one_necessary h))

theorem nest_psi_RH (h : ClassBounded nestPsiCost) : RiemannHypothesis :=
  nest_class_RH (nest_powers_iff.mpr h)

private theorem nest_small_sample {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ n : ℕ, 2 ≤ n → |thetaError n| ≤ D * nestScale n)
    {m b : ℕ} (hm : 2 ≤ m) (hb : 2 ≤ b) (hbm : b ≤ m) (hl : log (m:ℝ)^3 ≤ b) :
    |thetaError (m^2/b)| * log (m:ℝ) ≤ 2*D*m := by
  let n := m^2/b
  have hn : m ≤ n := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr
    rw [sq]; exact Nat.mul_le_mul_left _ hbm
  have hlm := log_natCast_nonneg m
  have hln := log_natCast_nonneg n
  have hlog : log (n:ℝ) ≤ 2 * log (m:ℝ) := by
    have ht := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (show 0 < n by omega))
      (Nat.cast_le (α := ℝ) |>.mpr (show n ≤ m^2 from Nat.div_le_self _ _))
    rw [Nat.cast_pow, log_pow] at ht
    simpa using ht
  have hs : nestScale n * log (m:ℝ) ≤ 2*m := by
    unfold nestScale
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt hln]
    have hnb : (n:ℝ)*b ≤ (m:ℝ)^2 := by exact_mod_cast (Nat.div_mul_le_self (m^2) b)
    linarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n:ℝ)*log (m:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n),hnb, sq_nonneg (m:ℝ)]
  refine (mul_le_mul_of_nonneg_right (h n (hm.trans hn)) hlm).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hs hd]

/-- Equivalence for the single selected reading. No assertion here
that the sharper error estimate controls the sum over all classes. -/
theorem nest_one_iff :
    ClassBounded nestOne ↔
      ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 2 ≤ n → |thetaError n| ≤ D * nestScale n := by
  refine ⟨nest_one_global,?_⟩
  rintro ⟨D,hd,h⟩
  obtain ⟨d,e,h₀⟩ := nest_at_height
  refine ⟨6*D,by positivity,?_⟩
  filter_upwards [h₀,eventually_ge_atTop 2] with m hm hm'
  intro u v huv
  obtain ⟨hf,_,_,hb,hbs,ham,hl,_,hx⟩ := hm
  obtain ⟨rfl,rfl⟩ := frontPair_unique huv hf
  rw [hx]
  have hy := nest_small_sample hd h hm' hb (hbs.trans ham) hl
  have hv := nest_small_sample hd h hm' (hb.trans hbs) ham
    (hl.trans (Nat.cast_le.mpr hbs))
  have ht := abs_sub (2 * thetaError (m^2/nestDenom m (e m)))
    (thetaError (m^2/(15*overlapLevel m*e m)))
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  have hlm := log_natCast_nonneg m
  linarith only [mul_le_mul_of_nonneg_right ht (pow_nonneg hlm 3),
    mul_le_mul_of_nonneg_right hy (sq_nonneg (log (m:ℝ))),
    mul_le_mul_of_nonneg_right hv (sq_nonneg (log (m:ℝ)))]

/-- It suffices to bound the terminal subtotal alone whenever the cut
does not exceed the exponent of the largest admissible row power. -/
theorem nest_terminal_RH {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ m : ℕ in atTop,
      let a := 15 * overlapLevel m
      let r := shiftDepth m a
      ∀ d e, FrontPair r d e →
      ∃ j T, j ≤ Nat.log 2 r ∧ j ≤ T ∧ a*e ≤ 2^T ∧
        nestTail m a r d e j T ≤ C * (m * log (m:ℝ)^2)) : RiemannHypothesis := by
  apply nest_scale_RH
  apply nest_one_global
  obtain ⟨d,e,h₀⟩ := nest_height
  refine ⟨C,hc,?_⟩
  filter_upwards [h,h₀,front_eventually] with m hm hh hf
  intro u v huv
  obtain ⟨_,s,t,hst,_,_,hgap,_⟩ := hf
  obtain ⟨rfl,rfl⟩ := frontPair_unique hst huv
  obtain ⟨hp,he,hl,hu,_,_,_,_,hL,hlog,_⟩ := hh
  obtain ⟨rfl,rfl⟩ := frontPair_unique huv hp
  obtain ⟨j,T,hj,hjt,ht,htail⟩ := hm _ _ hp
  obtain ⟨_,_,_,_,_,_,hbound⟩ := nest_selected m _ _ _ _ rfl rfl hp he hl hu hL hlog
  exact (hbound j T hj hjt ht hgap).trans htail

end PrimeGeometry.Layers
