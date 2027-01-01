module

public import FrontBand
public import FrontRange
public import FrontSieve

/-!
# The whole interval before the second surviving copy

A short interval after r contains two squarefree indices. These need
not be the first two surviving indices but give upper bounds for them.
If the interval length h satisfies a*h ≤ r, the first copy cannot
leave its first band before the second copy enters.
-/

public section

namespace PrimeGeometry.Layers

open Filter

theorem front_spacing (a r h y : ℕ) (ha : 1 ≤ a)
    (hs : r + h ≤ y^2) (hn : 4 * Nat.primeCounting y + 8 ≤ h) (hw : a*h ≤ r) :
    ∃ d e : ℕ, FrontPair r d e ∧ e ≤ r+h ∧ e ≤ 2*r ∧ a*e ≤ (a+1)*d := by
  have hr := (Nat.le_mul_of_pos_left h ha).trans hw
  obtain ⟨d,e,hp,he⟩ := frontPair_of_squarefree r h hr (two_squarefree r h y hs hn)
  refine ⟨d,e,hp,he,by omega,?_⟩
  have h₁ := Nat.mul_le_mul_left a he
  rw [mul_add] at h₁
  have h₂ := Nat.mul_le_mul_left a hp.1.le
  have h₃ := hp.1
  rw [add_mul,one_mul]
  omega

/-- This is eventual in m across all overlap levels. The input
sieve counts possible square divisors, independently of theta. -/
theorem front_eventually : ∀ᶠ m : ℕ in atTop,
    let l := overlapLevel m
    let a := 15*l
    let r := shiftDepth m a
    a < shiftLimit m ∧ ∃ d e : ℕ, FrontPair r d e ∧ e ≤ r + l/4 ∧
      e ≤ 2*r ∧ a*e ≤ (a+1)*d ∧
      frontReading m a r d e = removalWeight d * removalWeight (5*l) *
        (thetaError (m^2/(a*d)) - thetaError (m^2/(a*e))) := by
  filter_upwards [front_range] with m hm
  obtain ⟨hs,hp,ht,hw⟩ := hm
  have ha : 1 ≤ 15 * overlapLevel m := by unfold overlapLevel; omega
  obtain ⟨d,e,hde,he,he',hg⟩ := front_spacing _ _ _ _ ha ht hp hw
  refine ⟨hs,d,e,hde,he,he',hg,?_⟩
  have hd := hde.2.1
  rw [front_endpoints _ _ _ _ _ ha hde hg, depthWeight_window _ _ hde.1 (hd.le.trans he'),
    first_band_weight]
  ring

end PrimeGeometry.Layers
