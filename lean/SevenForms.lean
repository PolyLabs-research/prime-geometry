import QuasiPeriod
import SevenDefs

/-!
# The two cubic periods for seven twos

Compute the product of the visit divisors first. For 4+2+1 this is
gcd(n,10), so it may interact with the stride n. For 3+2+1+1 the visit
divisor is coprime to the stride and the two divisions separate.
-/

namespace PrimeGeometry.Layers

private theorem raw_visit (n : Nat) (cs : List Nat) (p : Partition cs)
    (large : 2*cs.sum < n) :
    (raw n cs).1 = visitFactor n cs * (census n (fullLabel n cs)).period := by
  obtain ⟨a,v,rfl,pos⟩ := (admissible n cs).mpr ⟨p,by omega⟩
  obtain ⟨vf,_,pf,_⟩ := full_max n a v pos
  exact (raw_full n _ vf pf).2.1

private theorem coprime_stride (n : Nat) (cs : List Nat) (p : Partition cs)
    (large : 2*cs.sum < n) (cop : Nat.gcd n (visitFactor n cs) = 1) :
    turnFactor n cs = visitFactor n cs * Nat.gcd n (raw n cs).1 := by
  rw [turnFactor, raw_visit n cs p large, Nat.gcd_mul_right_right_of_gcd_eq_one cop]

private theorem two_five (n : Nat) : Nat.gcd n 2 * Nat.gcd n 5 = Nat.gcd n 10 := by
  have table : ∀ t : Fin 10, t.val.gcd 2 * t.val.gcd 5 = t.val.gcd 10 := by decide
  have ht := table ⟨n%10,Nat.mod_lt _ (by decide)⟩
  have reduce (d : Nat) (h : d ∣ 10) : Nat.gcd (n%10) d = Nat.gcd n d := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod_of_dvd n h]
    exact (Nat.gcd_rec d n).symm.trans (Nat.gcd_comm _ _)
  simp only [reduce 2 (by decide), reduce 5 (by decide), reduce 10 (by decide)] at ht
  exact ht

/-- The two inner visits contribute a factor gcd(n,2). The next
    unreduced period is (n-5)²-5, giving another factor gcd(n,5). -/
private theorem visit_A (x : Nat) :
    visitFactor (x+15) csA = Nat.gcd (x+15) 10 := by
  change turnFactor (x+10) [2,1,1] = _
  have inner : visitFactor (x+10) [2,1,1] = Nat.gcd (x+15) 2 := by
    simp [visitFactor,census,fullLabel,restore,top,columns]
    exact (Nat.gcd_add_right_left_of_dvd (x+7) (by decide : 2 ∣ 8)).symm
  have cop : Nat.gcd (x+10) (visitFactor (x+10) [2,1,1]) = 1 := by
    rw [inner, ← Nat.gcd_assoc, show x+15 = (x+10)+5 by rfl, Nat.gcd_self_add_right,
      Nat.gcd_assoc, show Nat.gcd 5 2 = 1 by decide, Nat.gcd_one_right]
  have len : (raw (x+10) [2,1,1]).1 = (x+10)*(x+10)-5 := by
    simp [raw]
    grind
  rw [coprime_stride _ _ (by simp [Partition]) (by simp) cop,inner,len,
    Nat.gcd_mul_left_sub_right (by grind), ← two_five (x+15)]
  exact congrArg (Nat.gcd (x+15) 2 * ·) (Nat.gcd_add_self_left 5 (x+10)).symm

/-- The closed form for the rows 4+2+1. -/
theorem seven_formA (n : Nat) (hn : 15 ≤ n) :
    denA n * fullPeriod n csA = numA n := by
  obtain ⟨x,rfl⟩ : ∃ x, n = x+15 := ⟨n-15,by omega⟩
  let n := x+15
  have p : Partition csA := by simp [csA,Partition]
  have large : 2*csA.sum < n := by simp [csA,n]
  have len : (raw n csA).1 = numA n := by
    simp [csA,numA,raw,n]
    grind
  have factor : turnFactor n csA = Nat.gcd (n*visitFactor n csA) (raw n csA).1 := by
    rw [turnFactor, raw_visit n csA p large, Nat.mul_comm n, Nat.gcd_mul_left]
  have expand : numA n = n*n*(x+6) + (2*n+80) := by
    unfold n numA
    grind
  have dvd : n * Nat.gcd n 10 ∣ n*n*(x+6) :=
    Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.gcd_dvd_left _ _)) _
  have den : turnFactor n csA = denA n := by
    rw [factor, visit_A x, len, expand, Nat.gcd_add_left_right_of_dvd _ dvd]
    rfl
  rw [← den, ← (raw_turn n csA p large).2, len]

/-- The inner visit periods are coprime to the first two widths.
    At the third width, the unreduced period differs by four from
    (n-7)(n-8). -/
private theorem visit_B (x : Nat) :
    visitFactor (x+15) csB = Nat.gcd ((x+15)+1) 4 := by
  change turnFactor (x+8) [2,1] = _
  have inner : visitFactor (x+8) [2,1] = 1 := by
    simp [visitFactor,census,fullLabel,restore,top,columns]
    rw [show x+4+2 = x+5+1 by rfl,Nat.gcd_self_add_right,Nat.gcd_one_right]
  have cop : Nat.gcd (x+8) (visitFactor (x+8) [2,1]) = 1 := by simp [inner]
  have len : (raw (x+8) [2,1]).1 = (x+8)*(x+7)-4 := by
    simp [raw]
    grind
  rw [coprime_stride _ _ (by simp [Partition]) (by simp) cop, inner,
    Nat.one_mul, len, Nat.gcd_mul_left_sub_right (by grind)]
  exact (Nat.gcd_add_right_left_of_dvd (x+8) (by decide : 4 ∣ 8)).symm

/-- The closed form for the rows 3+2+1+1. -/
theorem seven_formB (n : Nat) (hn : 15 ≤ n) :
    denB n * fullPeriod n csB = numB n := by
  obtain ⟨x,rfl⟩ : ∃ x, n = x+15 := ⟨n-15,by omega⟩
  let n := x+15
  have p : Partition csB := by simp [csB,Partition]
  have large : 2*csB.sum < n := by simp [csB,n]
  have len : (raw n csB).1 = numB n := by
    simp [csB,numB,raw,n]
    grind
  have cop : Nat.gcd n (visitFactor n csB) = 1 := by
    rw [visit_B x, ← Nat.gcd_assoc, Nat.gcd_self_add_right, Nat.gcd_one_right, Nat.gcd_one_left]
  have expand : numB n = n*(n*(x+1)+31) + 110 := by
    unfold n numB
    grind
  have den : turnFactor n csB = denB n := by
    rw [coprime_stride n csB p large cop, visit_B x, len, expand, Nat.gcd_mul_left_add_right]
    rfl
  rw [← den, ← (raw_turn n csB p large).2, len]

end PrimeGeometry.Layers
