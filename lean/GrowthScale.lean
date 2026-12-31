import GrowthBase

/-!
# A scale that survives the turn conversion

Write L for the visit period, R for its descent count, H for the first
column height, and D for the product of the joint-period multipliers.
Then 2 n R + L = 2 H L + D. The identity also holds at the empty label.
It implies both divisibility statements needed in the lower bound.
-/

namespace PrimeGeometry.Layers
open PrimeGeometry.Patterns

theorem shorter_cycles (n H d : Nat) (a : Label)
    (pos : 0 < (census n ((H,d)::a)).cycles) :
    0 < (census (n+1-2*H) a).cycles := by
  rw [census] at pos
  exact Nat.pos_of_mul_pos_right pos

/-- In a realized layer the contribution of extra pairs is integral.
    Read the rotating pattern for one joint period P. -/
theorem marks_div (h M d : Nat) (s : Stats) (hh : 0 < h) (dv : d ∣ h)
    (pos : 0 < (restore h M d s).cycles) : h ∣ Nat.lcm s.period d * M := by
  have hd := Nat.pos_of_dvd_of_pos dv hh
  have hn : 0 < indexedCount h M d :=
    Nat.pos_of_mul_pos_left (Nat.pos_of_div_pos (Nat.pos_of_mul_pos_left pos))
  rw [indexedCount_eq h M d hh dv] at hn
  obtain ⟨m,hm⟩ := List.exists_mem_of_length_pos hn
  obtain ⟨len,sum,per⟩ := (mem_exactPatterns h M d m hd).mp hm
  have eq := extra_total_mul m (Nat.lcm s.period d) ((per _).mpr (Nat.dvd_lcm_right _ _))
  rw [len,sum] at eq
  rw [← eq]
  exact Nat.dvd_mul_left _ _

/-- Before changing the width, the extra pairs raise the coefficient
    of P from 2A to 2H. -/
private theorem scale_step {h L R A D P H : Nat}
    (inv : 2*h*R + L = 2*A*L + D) (order : A ≤ H)
    (mult : L ∣ P) (marks : h ∣ P*(H-A)) :
    2*h*(P/L*R + P*(H-A)/h) + P = 2*H*P + D*(P/L) := by
  have scale_eq : 2*h*(P/L*R) + P = 2*A*P + D*(P/L) := by
    have eq := congrArg (· * (P/L)) inv
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_div_cancel' mult] at eq
    rw [Nat.mul_comm (P/L) R]
    simpa only [Nat.mul_assoc] using eq
  rw [Nat.mul_add, Nat.mul_assoc 2 h (P*(H-A)/h), Nat.mul_div_cancel' marks]
  have diff : 2*H*P = 2*A*P + 2*(P*(H-A)) := by
    rw [Nat.mul_comm P (H-A), ← Nat.mul_assoc, ← Nat.add_mul, ← Nat.mul_add,
      Nat.add_sub_of_le order]
  omega

theorem scale_spec (n : Nat) (a : Label) (ha : Valid n a) (pos : 0 < (census n a).cycles) :
    0 < scale n a ∧ scale n a ≤ (census n a).period ∧
    2*n*(census n a).descents + (census n a).period =
      2*top a*(census n a).period + scale n a := by
  induction a generalizing n with
  | nil => simp [top, columns, scale, census]
  | cons p a ih =>
    obtain ⟨H,d⟩ := p
    obtain ⟨_,width,order,dv,tail⟩ := ha
    let h := n+1-2*H
    let s := census h a
    let P := Nat.lcm s.period d
    let I := P/s.period*s.descents + P*(H-top a)/h
    have hh : 0 < h := Nat.sub_pos_of_lt width
    have hp : 0 < s.period := census_pos h a tail
    have joint : 0 < P := Nat.lcm_pos hp (Nat.pos_of_dvd_of_pos dv hh)
    have mult : s.period ∣ P := Nat.dvd_lcm_left _ _
    obtain ⟨dp,le,inv⟩ := ih h tail (shorter_cycles n H d a pos)
    rw [census] at pos
    have marks := marks_div h (H-top a) d s hh dv pos
    have scaled : 2*h*I + P = 2*H*P + scale h a*(P/s.period) :=
      scale_step inv order mult marks
    rw [scale,census]
    refine ⟨Nat.mul_pos dp (Nat.div_pos (Nat.le_of_dvd joint mult) hp),?_,?_⟩
    · change scale h a*(P/s.period) ≤ P + 2*I
      have bound := Nat.mul_le_mul_right (P/s.period) le
      change scale h a*(P/s.period) ≤ s.period*(P/s.period) at bound
      rw [Nat.mul_div_cancel' mult] at bound
      exact Nat.le_trans bound (Nat.le_add_right _ _)
    · change 2*n*I + (P + 2*I) = 2*H*(P + 2*I) + scale h a*(P/s.period)
      have w : n+1 = h+2*H := (Nat.sub_add_cancel (Nat.le_of_lt width)).symm
      have eq := congrArg (· * I) w
      simp only [Nat.add_mul,Nat.one_mul] at eq
      rw [Nat.mul_add (2*H), Nat.mul_assoc 2 n,
        Nat.mul_comm (2*H) (2*I), Nat.mul_assoc 2 I, Nat.mul_comm I (2*H)]
      rw [Nat.mul_assoc 2 h] at scaled
      omega

/-- The reduced width divides the layer scale times its number of
    extra pairs. In particular a single extra pair forces the full width. -/
theorem scale_width (n H d : Nat) (a : Label) (ha : Valid n ((H,d)::a))
    (pos : 0 < (census n ((H,d)::a)).cycles) :
    (n+1-2*H) ∣ (H-top a) * scale n ((H,d)::a) := by
  obtain ⟨_,width,order,dv,tail⟩ := ha
  let h := n+1-2*H
  let s := census h a
  let P := Nat.lcm s.period d
  have inv := (scale_spec h a tail (shorter_cycles n H d a pos)).2.2
  rw [census] at pos
  have marks := marks_div h (H-top a) d s (Nat.sub_pos_of_lt width) dv pos
  have eq := scale_step inv order (Nat.dvd_lcm_left s.period d) marks
  rw [scale]
  change h ∣ (H-top a) * (scale h a*(P/s.period))
  rw [Nat.mul_comm, Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd marks (2*H)),
    ← Nat.mul_assoc, ← Nat.add_mul, ← eq, Nat.add_mul]
  exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _) _) marks

/-- Passing to complete turns removes only a divisor of the scale. -/
theorem scale_stride (n : Nat) (a : Label) (ha : Valid n a) (pos : 0 < (census n a).cycles) :
    Nat.gcd n (census n a).period ∣ scale n a := by
  have h := Nat.gcd_dvd_right n (census n a).period
  rw [Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd h (2*top a)),
    ← (scale_spec n a ha pos).2.2]
  exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd
    (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left _ _) _) _) h

end PrimeGeometry.Layers
