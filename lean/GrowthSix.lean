import GrowthBase

/-!
# A cubic and a quadratic at budget six

For the partition 3 + 2 + 1, each layer has one extra mark. Hence
its least spacing period is the full width. The common divisors in
the resulting cubic formula depend only on the width modulo 72.
The partition 5 + 1 gives a quadratic competitor.
-/

namespace PrimeGeometry.Layers

/-- Clear the common divisor in a layer carrying one extra mark. -/
private theorem one_mark (h : Nat) (s : Stats) (hh : 0 < h) (hl : 0 < s.period) :
    Nat.gcd s.period h * (restore h 1 h s).period =
      (h+2) * s.period + 2*h*s.descents ∧
    Nat.gcd s.period h * (restore h 1 h s).descents = h*s.descents + s.period := by
  let g := Nat.gcd s.period h
  let P := Nat.lcm s.period h
  have lcm : g * P = s.period * h := Nat.gcd_mul_lcm _ _
  have first : g * (P / s.period) = h := by
    apply Nat.mul_right_cancel hl
    rw [Nat.mul_assoc, Nat.div_mul_cancel (Nat.dvd_lcm_left _ _), lcm, Nat.mul_comm]
  have second : g * (P / h) = s.period := by
    apply Nat.mul_right_cancel hh
    rw [Nat.mul_assoc, Nat.div_mul_cancel (Nat.dvd_lcm_right _ _), lcm]
  have total : g * (P / s.period * s.descents + P / h) = h*s.descents + s.period := by
    rw [Nat.mul_add, ← Nat.mul_assoc, first, second]
  simp only [restore, Nat.mul_one]
  refine ⟨?_,total⟩
  change g * (P + 2 * (P / s.period * s.descents + P / h)) = _
  rw [Nat.mul_add,lcm,← Nat.mul_assoc,Nat.mul_comm g 2,Nat.mul_assoc,total]
  grind

/-- Put m = n − 9. The inner widths are m and m+1, with the
    outermost gap pattern running over m+4 gaps. -/
private theorem raw_cubic (m : Nat) (hm : 0 < m) :
    Nat.gcd (m+4) 4 *
      (restore (m+4) 1 (m+4)
        (restore (m+1) 1 (m+1) (restore m 1 m ⟨1,0,1⟩))).period =
    (m+9)*(m+8)*m + 72 := by
  let r := restore m 1 m ⟨1,0,1⟩
  let s := restore (m+1) 1 (m+1) r
  have inner : r.period = m+2 ∧ r.descents = 1 := by
    simp [r,restore,Nat.div_self hm]
  have mid := one_mark (m+1) r (by omega) (by omega)
  have cop : Nat.gcd r.period (m+1) = 1 := by
    rw [inner.1, show m+2 = (m+1)+1 from rfl, Nat.gcd_self_add_left, Nat.gcd_one_left]
  change Nat.gcd r.period (m+1) * s.period = _ ∧
    Nat.gcd r.period (m+1) * s.descents = _ at mid
  rw [cop,Nat.one_mul,Nat.one_mul,inner.1,inner.2] at mid
  have eq : s.period + 4 = (m+4)*(m+3) := by grind
  have outer := one_mark (m+4) s (by omega) (by omega)
  have g : Nat.gcd s.period (m+4) = Nat.gcd (m+4) 4 := by
    have bound : 4 ≤ (m+4)*(m+3) := by omega
    have diff : s.period = (m+4)*(m+3) - 4 := by omega
    rw [diff,Nat.gcd_mul_left_sub_left bound,Nat.gcd_comm]
  change Nat.gcd (m+4) 4 * (restore (m+4) 1 (m+4) s).period = _
  rw [← g,outer.1,mid.1,mid.2]
  grind

/-- The first return of the full 3 + 2 + 1 label, in turns. -/
theorem six_cubic (n : Nat) (hn : 10 ≤ n) :
    turnPeriod n (census n [(3,n-5),(2,n-8),(1,n-9)]) *
      (Nat.gcd (n-5) 4 * Nat.gcd n 72) = n * (n-1) * (n-9) + 72 := by
  let s := census n [(3,n-5),(2,n-8),(1,n-9)]
  have raw : Nat.gcd (n-5) 4 * s.period = n * (n-1) * (n-9) + 72 := by
    unfold s
    obtain ⟨m,rfl⟩ : ∃ m, n = m+9 := ⟨n-9,by omega⟩
    exact raw_cubic m (by omega)
  have cop : Nat.gcd n (Nat.gcd (n-5) 4) = 1 := by
    rw [← Nat.gcd_assoc, Nat.gcd_self_sub_right (show 5 ≤ n by omega),
      Nat.gcd_assoc, show Nat.gcd 5 4 = 1 by decide, Nat.gcd_one_right]
  have stride : Nat.gcd n s.period = Nat.gcd n 72 := by
    rw [← Nat.gcd_mul_right_right_of_gcd_eq_one cop, raw, Nat.mul_assoc,
      Nat.gcd_mul_left_add_right]
  change s.period / Nat.gcd n s.period * _ = _
  rw [← stride,Nat.mul_comm (Nat.gcd (n-5) 4),← Nat.mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),Nat.mul_comm,raw]

private theorem no_mark (h : Nat) (s : Stats) (hs : 0 < s.period) :
    (restore h 0 1 s).period = s.period + 2*s.descents ∧
    (restore h 0 1 s).descents = s.descents := by
  simp [restore,Nat.div_self hs]

/-- The innermost mark is followed by three layers without marks. -/
private theorem raw_square (m : Nat) (hm : 0 < m) :
    Nat.gcd (m+4) 4 *
      (restore (m+4) 1 (m+4)
        (restore (m+3) 0 1 (restore (m+2) 0 1
          (restore (m+1) 0 1 (restore m 1 m ⟨1,0,1⟩))))).period + 8 =
    (m+8)*(m+8) := by
  let r := restore m 1 m ⟨1,0,1⟩
  let s := restore (m+1) 0 1 r
  let t := restore (m+2) 0 1 s
  let u := restore (m+3) 0 1 t
  have inner : r.period = m+2 ∧ r.descents = 1 := by
    simp [r,restore,Nat.div_self hm]
  have a : s.period = r.period + 2*r.descents ∧ s.descents = r.descents :=
    no_mark _ r (by omega)
  have b : t.period = s.period + 2*s.descents ∧ t.descents = s.descents :=
    no_mark _ s (by omega)
  have c : u.period = t.period + 2*t.descents ∧ u.descents = t.descents :=
    no_mark _ t (by omega)
  have len : u.period = m+8 := by omega
  have des : u.descents = 1 := by omega
  have g : Nat.gcd u.period (m+4) = Nat.gcd (m+4) 4 := by
    rw [len, show m+8 = (m+4)+4 from rfl, Nat.gcd_self_add_left, Nat.gcd_comm]
  change Nat.gcd (m+4) 4 * (restore (m+4) 1 (m+4) u).period + 8 = _
  rw [← g,(one_mark _ _ (by omega) (by omega)).1,len,des]
  grind

/-- The corresponding first return for the 5 + 1 label. -/
theorem six_rival (n : Nat) (hn : 10 ≤ n) :
    turnPeriod n (census n [(2,n-3),(1,1),(1,1),(1,1),(1,n-7)]) *
      (Nat.gcd (n-3) 4 * Nat.gcd n 7) = (n+1)*(n+1)-8 := by
  let s := census n [(2,n-3),(1,1),(1,1),(1,1),(1,n-7)]
  have raw : Nat.gcd (n-3) 4 * s.period + 8 = (n+1)*(n+1) := by
    unfold s
    obtain ⟨m,rfl⟩ : ∃ m, n = m+7 := ⟨n-7,by omega⟩
    exact raw_square m (by omega)
  have cop : Nat.gcd n (Nat.gcd (n-3) 4) = 1 := by
    rw [← Nat.gcd_assoc, Nat.gcd_self_sub_right (show 3 ≤ n by omega),
      Nat.gcd_assoc, show Nat.gcd 3 4 = 1 by decide, Nat.gcd_one_right]
  have stride : Nat.gcd n s.period = Nat.gcd n 7 := by
    have sq : (n+1)*(n+1) = n*(n+2)+1 := by grind
    have eq : Nat.gcd (n-3) 4 * s.period = n*(n+2)-7 := by omega
    rw [← Nat.gcd_mul_right_right_of_gcd_eq_one cop, eq,
      Nat.gcd_mul_left_sub_right (by omega)]
  change s.period / Nat.gcd n s.period * _ = _
  rw [← stride,Nat.mul_comm (Nat.gcd (n-3) 4),← Nat.mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),Nat.mul_comm]
  omega

end PrimeGeometry.Layers
