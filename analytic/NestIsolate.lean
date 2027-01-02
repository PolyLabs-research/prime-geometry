module

public import NestLCM

/-!
# A class with a single nonzero source

Let i be the largest power of two up to r. For a product q n to
reach the class of p i, its band location q must carry at least
as many factors of two as p. If all the other jumps at such
locations vanish, only the one source (p,i) remains in this class.
The two correction widths are excluded by their common factor 15.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private theorem nest_top_index {r i t n : ℕ} (hi : i = 2^t) (hhi : r < 2*i)
    (hn : n ∈ Ioc 0 r) :
    padicValNat 2 n ≤ t ∧ (padicValNat 2 n = t → n = i) := by
  obtain ⟨hn,hn'⟩ := mem_Ioc.mp hn
  constructor
  · by_contra! h
    have hd := (pow_dvd_pow 2 (show t+1 ≤ padicValNat 2 n from h)).trans pow_padicValNat_dvd
    rw [pow_succ', ←hi] at hd
    exact hhi.not_ge ((Nat.le_of_dvd hn hd).trans hn')
  · intro h
    have hd : i ∣ n := by rw [hi, ←h]; exact pow_padicValNat_dvd
    obtain ⟨k,rfl⟩ := hd
    have hk : k < 2 := Nat.lt_of_mul_lt_mul_left (a := i) (by omega)
    have hk' : 0 < k := Nat.pos_of_mul_pos_left hn
    rw [show k = 1 by omega, mul_one]

private theorem nest_correct_out {m a r i h t n : ℕ} (ha : a = 15*overlapLevel m)
    (hi : i = 2^t) (hbig : 2*a*r < 15*(2^h*i)) (hn : 1 ≤ n) (hle : n ≤ 2*r) :
    padicValNat 2 (a*n) ≠ h+t := by
  intro hval
  have hd : 15 ∣ a*n := by rw [ha,mul_assoc]; exact dvd_mul_right _ _
  have hd' : 2^(h+t) ∣ a*n := by rw [← hval]; exact pow_padicValNat_dvd
  have hc : Nat.Coprime 15 2 := by decide
  have hdiv := (hc.pow_right _).mul_dvd_of_dvd_of_dvd hd hd'
  rw [pow_add, ← hi] at hdiv
  have ha' : 1 ≤ a := by unfold overlapLevel at ha; omega
  apply hbig.not_ge
  refine (Nat.le_of_dvd (Nat.mul_pos ha' hn) hdiv).trans ?_
  rw [Nat.mul_assoc 2, Nat.mul_left_comm 2]
  exact Nat.mul_le_mul_left a hle

/-- Whenever the jump at p is isolated among all band locations divisible by
2^h, taking the class of p i in the endpoint cost retains that term in full. -/
theorem nest_isolate_eq (m a r d e p i h t : ℕ) (ha : a = 15*overlapLevel m)
    (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r)
    (hp : p ∈ Icc a (2*a)) (hh : padicValNat 2 p = h) (hi : i = 2^t)
    (hlo : i ≤ r) (hhi : r < 2*i)
    (huniq : ∀ q ∈ Icc a (2*a), 2^h ∣ q → q ≠ p → nestJump m a q = 0)
    (hbig : 2*a*r < 15*(2^h*i)) :
    h+t ∈ (Ioc 0 (2*a*r)).image (padicValNat 2) ∧
    nestJump m a p * removalWeight i * classEndpoint m (a*e) (p*i) =
      ∑ v ∈ (Ioc 0 (2*a*r)).filter (fun v => padicValNat 2 v = h+t),
        mergedWidth m a r d e v * classEndpoint m (a*e) v := by
  have ha' : 1 ≤ a := by unfold overlapLevel at ha; omega
  have hip : 0 < i := hi ▸ by positivity
  have hpp := ha'.trans (mem_Icc.mp hp).1
  have hv : padicValNat 2 (p*i) = h+t := by
    rw [padicValNat.mul (by omega) hip.ne', hh, hi, padicValNat.prime_pow]
  let f := fun u => if padicValNat 2 u = h+t then classEndpoint m (a*e) u else 0
  let F := fun q => ∑ n ∈ Ioc 0 r, removalWeight n * f (q*n)
  have hF : F p = removalWeight i * classEndpoint m (a*e) (p*i) := by
    unfold F
    rw [sum_eq_single_of_mem i (mem_Ioc.mpr ⟨hip,hlo⟩)]
    · simp [f,hv]
    intro n hn hne
    have hnv : padicValNat 2 (p*n) ≠ h+t := by
      rw [padicValNat.mul (by omega) (mem_Ioc.mp hn).1.ne', hh]
      exact fun hv' => hne ((nest_top_index hi hhi hn).2 (Nat.add_left_cancel hv'))
    simp [f,hnv]
  have hband : (∑ q ∈ Icc a (2*a), nestJump m a q * F q) =
      nestJump m a p * removalWeight i * classEndpoint m (a*e) (p*i) := by
    rw [sum_eq_single_of_mem p hp, hF, mul_assoc]
    intro q hq hne
    by_cases hdiv : 2^h ∣ q
    · rw [huniq q hq hdiv hne, zero_mul]
    have hqp := ha'.trans (mem_Icc.mp hq).1
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun n hn => ?_
    have hnv : padicValNat 2 (q*n) ≠ h+t := by
      rw [padicValNat.mul (by omega) (mem_Ioc.mp hn).1.ne']
      intro hval
      have := (nest_top_index hi hhi hn).1
      exact hdiv ((pow_dvd_pow 2 (show h ≤ padicValNat 2 q by omega)).trans pow_padicValNat_dvd)
    simp [f,hnv]
  have hwidth : widthForm m a r d e f =
      nestJump m a p * removalWeight i * classEndpoint m (a*e) (p*i) := by
    rw [← hband, nest_jump, widthForm]
    have hf₁ : f (a*d) = 0 := ite_eq_right (nest_correct_out ha hi hbig hd (he.le.trans hg))
    have hf₂ : f (a*e) = 0 := ite_eq_right (nest_correct_out ha hi hbig (hd.trans he.le) hg)
    simp only [hf₁,hf₂,sub_self,mul_zero,add_zero,F,mul_sub,sum_sub_distrib]
  have hmem : h+t ∈ (Ioc 0 (2*a*r)).image (padicValNat 2) :=
    mem_image.mpr ⟨p*i,mem_Ioc.mpr ⟨Nat.mul_pos hpp hip,Nat.mul_le_mul (mem_Icc.mp hp).2 hlo⟩,hv⟩
  refine ⟨hmem,?_⟩
  rw [← hwidth, widthForm_merged _ _ _ _ _ ha' (by omega) hd he hg]
  simp only [sum_filter,f,mul_ite,mul_zero]

theorem nest_isolate (m a r d e p i h t : ℕ) (ha : a = 15*overlapLevel m)
    (hr : r = shiftDepth m a) (hd : 1 ≤ d) (he : d < e) (hg : e ≤ 2*r)
    (hp : p ∈ Icc a (2*a)) (hh : padicValNat 2 p = h) (hi : i = 2^t)
    (hlo : i ≤ r) (hhi : r < 2*i)
    (huniq : ∀ q ∈ Icc a (2*a), 2^h ∣ q → q ≠ p → nestJump m a q = 0)
    (hbig : 2*a*r < 15*(2^h*i)) :
    |nestJump m a p * removalWeight i * classEndpoint m (a*e) (p*i)| ≤ endpointCost m d e := by
  obtain ⟨hmem,hval⟩ := nest_isolate_eq m a r d e p i h t ha hd he hg hp hh hi hlo hhi huniq hbig
  dsimp only [endpointCost,groupCost]
  rw [←ha,←hr,hval]
  exact single_le_sum (f := fun k => |∑ v ∈ (Ioc 0 (2*a*r)).filter (fun v => padicValNat 2 v = k),
    mergedWidth m a r d e v * classEndpoint m (a*e) v|) (fun _ _ => abs_nonneg _) hmem

/-- No shell below the final row exponent contributes to this class. -/
theorem nest_keep_class (m a r d e p h t j T : ℕ) (ha : a = 15*overlapLevel m)
    (hde : FrontPair r d e) (hg : e ≤ 2*r) (hgap : a*e ≤ (a+1)*d)
    (hh : padicValNat 2 p = h)
    (huniq : ∀ q ∈ Icc a (2*a), 2^h ∣ q → q ≠ p → nestJump m a q = 0)
    (hj : j ≤ t) (hT : a*e ≤ 2^T) (hjt : j ≤ T) (x : ℕ → ℝ) :
    repeatReading (2*a*r) (a*e) (mergedWidth m a r d e) (h+t) x =
      nestTerminal m a r d e j T (h+t) x := by
  rw [nest_reading _ _ _ _ _ _ _ _ ha hde hg hgap hT]
  unfold nestTerminal nestVector
  rw [← sum_range_add_sum_Ico _ hjt]
  have hzero : (∑ l ∈ range j, ∑ q ∈ Icc a (2*a), nestShellWeight (padicValNat 2 q) (h+t) l *
      (nestJump m a q * nestDelta (a*e) q l x)) = 0 := by
    refine sum_eq_zero fun l hl => sum_eq_zero fun q hq => ?_
    have ht := mem_range.mp hl
    by_cases hq' : h+t ≤ padicValNat 2 q + l
    · have hdiv := (pow_dvd_pow 2 (show h ≤ padicValNat 2 q by omega)).trans pow_padicValNat_dvd
      have hne : q ≠ p := by intro hz; rw [hz,hh] at hq'; omega
      rw [huniq q hq hdiv hne,zero_mul,mul_zero]
    · simp [nestShellWeight,hq']
  rw [hzero,zero_add]

end PrimeGeometry.Layers
