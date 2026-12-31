import GrowthFull
import Growth

/-!
# Divisors at full spacing

The unreduced recurrence multiplies each active layer by its width.
Replacing the product by the joint period removes one common divisor.
The resulting product of divisors accounts for both visit statistics.
-/

namespace PrimeGeometry.Layers

/-- Accumulate the factors removed while rebuilding the visit period.
    The conversion to whole turns comes afterwards. -/
def visitFactor (n : Nat) : List Nat → Nat
  | [] => 1
  | H :: cs =>
    let h := n+1-2*H
    let d := if cs.headD 0 < H then h else 1
    visitFactor h cs * Nat.gcd d (census h (fullLabel h cs)).period

private theorem joint_factor (h M d : Nat) (s : Stats) (hh : 0 < h)
    (hp : 0 < s.period) (hd : d = if M = 0 then 1 else h) :
    let q := Nat.gcd d s.period
    let P := Nat.lcm s.period d
    0 < q ∧ q*P = d*s.period ∧ q*(P/s.period) = d ∧ q*(P*M/h) = M*s.period := by
  let q := Nat.gcd d s.period
  let P := Nat.lcm s.period d
  have main : q * P = d * s.period := by
    unfold q P
    rw [Nat.lcm_comm, Nat.gcd_mul_lcm]
  refine ⟨Nat.gcd_pos_of_pos_right _ hp, main, ?_, ?_⟩
  · rw [← Nat.mul_div_assoc _ (Nat.dvd_lcm_left _ _), main, Nat.mul_div_cancel _ hp]
  · by_cases zero : M = 0
    · simp [zero]
    have eq : d = h := by simpa [zero] using hd
    have marks : h ∣ P*M := Nat.dvd_mul_right_of_dvd
      (show h ∣ P from eq ▸ Nat.dvd_lcm_right s.period d) _
    rw [← Nat.mul_div_assoc _ marks, ← Nat.mul_assoc, main, eq,
      Nat.mul_assoc, Nat.mul_div_cancel_left _ hh, Nat.mul_comm]

/-- The full label removes precisely the factors recorded in visitFactor. -/
theorem raw_full (n : Nat) (cs : List Nat) (v : Valid n (fullLabel n cs))
    (pos : 0 < (census n (fullLabel n cs)).cycles) :
    0 < visitFactor n cs ∧
    (raw n cs).1 = visitFactor n cs * (census n (fullLabel n cs)).period ∧
    (raw n cs).2 = visitFactor n cs * (census n (fullLabel n cs)).descents := by
  induction cs generalizing n with
  | nil => exact ⟨Nat.zero_lt_one,rfl,rfl⟩
  | cons H cs ih =>
    let h := n+1-2*H
    let d := if cs.headD 0 < H then h else 1
    let M := H-cs.headD 0
    let s := census h (fullLabel h cs)
    let c := visitFactor h cs
    let q := Nat.gcd d s.period
    let P := Nat.lcm s.period d
    have height : top (fullLabel h cs) = cs.headD 0 := by cases cs <;> rfl
    have hd : d = if M = 0 then 1 else h := by unfold d M; split <;> split <;> omega
    rw [fullLabel, Valid] at v
    obtain ⟨_,room,_,_,tail⟩ := v
    rw [fullLabel] at pos
    obtain ⟨hc,len,des⟩ := ih h tail (shorter_cycles n H d (fullLabel h cs) pos)
    obtain ⟨hq,main,one,two⟩ := joint_factor h M d s (Nat.sub_pos_of_lt room)
      (census_pos _ _ tail) hd
    have scaled : d*(raw h cs).1 = (c*q)*P := by
      rw [len,Nat.mul_assoc c,main,Nat.mul_left_comm]
    have marks : d*(raw h cs).2 + M*(raw h cs).1 =
        (c*q) * (restore h M d s).descents := by
      rw [des,len, Nat.mul_left_comm d c, Nat.mul_left_comm M c, ← Nat.mul_add]
      change c*(d*s.descents + M*s.period) = (c*q)*(P/s.period*s.descents + P*M/h)
      rw [Nat.mul_assoc c, Nat.mul_add q, ← Nat.mul_assoc q,one,two]
    rw [fullLabel, census, height]
    refine ⟨Nat.mul_pos hc hq,?_,?_⟩
    · change (if M = 0 then 1 else h)*(raw h cs).1 +
        2*((if M = 0 then 1 else h)*(raw h cs).2 + M*(raw h cs).1) =
        (c*q)*(P + 2*(restore h M d s).descents)
      rw [← hd,marks,scaled,Nat.mul_add (c*q),Nat.mul_left_comm 2]
    · change (if M = 0 then 1 else h)*(raw h cs).2 + M*(raw h cs).1 =
        (c*q)*(restore h M d s).descents
      rw [← hd, marks]

/-- The columns are unchanged by the choice of full spacing. -/
theorem full_columns (n : Nat) (cs : List Nat) : columns (fullLabel n cs) = cs := by
  induction cs generalizing n with
  | nil => rfl
  | cons H cs ih =>
    rw [fullLabel]
    exact congrArg (H :: ·) (ih _)

/-- Every local divisor is bounded by a constant depending only on the budget. -/
theorem factor_bound (n b : Nat) (cs : List Nat) (v : Valid n (fullLabel n cs))
    (pos : 0 < (census n (fullLabel n cs)).cycles) (le : cs.sum ≤ b) :
    Nat.gcd n (census n (fullLabel n cs)).period ≤ (2*b+1)^b := by
  have ov := scale_gcd_bound b n n _ v (Nat.le_refl _)
    (by rw [full_columns]; omega)
  rw [full_columns] at ov
  have dv : Nat.gcd n (census n (fullLabel n cs)).period ∣
      Nat.gcd n (scale n (fullLabel n cs)) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (scale_stride _ _ v pos)
  have hn := (family_count n _ v).width
  exact Nat.le_trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn) dv)
    (Nat.le_trans ov (Nat.pow_le_pow_right (show 0 < 2*b+1 by omega) le))

end PrimeGeometry.Layers
