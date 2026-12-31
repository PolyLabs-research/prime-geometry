import QuasiPeriod
import TenDefs

/-!
# The staircase quartic for ten twos

Each strict drop removes a gcd at the preceding width. In the raw
recurrence, the new numerator is the old one times the width plus
the product of the earlier widths. This leaves four triple products
in the gcd at the final stride.
-/

namespace PrimeGeometry.Layers

private theorem factor_step (n h H z : Nat) (cs : List Nat)
    (p : Partition (H::cs)) (large : 2*(H::cs).sum < n)
    (active : cs.headD 0 < H) (width : n+1-2*H = h)
    (step : (raw n (H::cs)).1 = n*(raw h cs).1 + z) :
    turnFactor n (H::cs) = Nat.gcd (n*turnFactor h cs) z := by
  have raw_eq : (raw n (H::cs)).1 =
      visitFactor n (H::cs) * (census n (fullLabel n (H::cs))).period := by
    obtain ⟨a,v,cols,pos⟩ := (admissible n (H::cs)).mpr ⟨p,by omega⟩
    obtain ⟨vf,_,pf,_⟩ := full_max n a v pos
    rw [cols] at vf pf
    exact (raw_full n _ vf pf).2.1
  have gcd : turnFactor n (H::cs) =
      Nat.gcd (n*visitFactor n (H::cs)) (raw n (H::cs)).1 := by
    rw [turnFactor,raw_eq,Nat.mul_comm n,Nat.gcd_mul_left]
  have vf : visitFactor n (H::cs) = turnFactor h cs := by
    rw [visitFactor,ite_eq_left active,width]
    rfl
  have tail : Partition cs :=
    ⟨fun x hx => p.1 x (.tail _ hx), (List.pairwise_cons.mp p.2).2⟩
  have small : 2*cs.sum < h := by rw [List.sum_cons] at large; omega
  have dvd : turnFactor h cs ∣ (raw h cs).1 := ⟨_,(raw_turn h cs tail small).2⟩
  rw [gcd,vf,step,Nat.gcd_add_left_right_of_dvd _ (Nat.mul_dvd_mul_left n dvd)]

private theorem four_factors (x : Nat) :
    turnFactor (x+21) [4,3,2,1] = tenDiv (x+21) := by
  have one := factor_step (x+6) (x+5) 1 1 []
    (by simp [Partition]) (by simp) (by decide) rfl (by simp [raw])
  have two := factor_step (x+9) (x+6) 2 (x+5) [1]
    (by simp [Partition]) (by simp) (by decide) rfl (by simp [raw]; grind)
  have three := factor_step (x+14) (x+9) 3 ((x+6)*(x+5)) [2,1]
    (by simp [Partition]) (by simp) (by decide) rfl (by simp [raw]; grind)
  have four := factor_step (x+21) (x+14) 4 ((x+9)*(x+6)*(x+5)) [3,2,1]
    (by simp [Partition]) (by simp) (by decide) rfl (by simp [raw]; grind)
  rw [four,three,two,one,Nat.gcd_one_right,Nat.mul_one,
    ← Nat.gcd_mul_left, ← Nat.mul_assoc, ← Nat.gcd_mul_left,
    ← Nat.mul_assoc,Nat.gcd_assoc,Nat.gcd_assoc]
  rfl

/-- Exactly the longest turn period for the partition 4+3+2+1,
    with its denominator cleared. -/
theorem ten_form (n : Nat) (hn : 21 ≤ n) :
    tenDiv n * fullPeriod n [4,3,2,1] = tenNum n := by
  obtain ⟨x,rfl⟩ : ∃ x, n = x+21 := ⟨n-21,by omega⟩
  rw [← four_factors, ← (raw_turn (x+21) [4,3,2,1] (by simp [Partition]) (by simp)).2]
  unfold tenNum
  apply Nat.eq_sub_of_add_eq
  simp [raw]
  grind

end PrimeGeometry.Layers
