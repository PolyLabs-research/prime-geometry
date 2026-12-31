import TenDefs
import LeastPeriod
import SixMaximum

/-!
# Exact periods of the eventual cubic and quartic divisors

The four products for ten twos have a constant linear combination.
This yields a period of 2880 before one finite reduction to 720.
Each prime shift of the final period fails at the same width.
-/

namespace PrimeGeometry.Layers

theorem tenDiv_dvd (n : Nat) (hn : 16 ≤ n) : tenDiv n ∣ 2880 := by
  obtain ⟨x,rfl⟩ : ∃ x, n = x+16 := ⟨n-16,by omega⟩
  let a := (x+16)*(x+9)*(x+4)
  let b := (x+16)*(x+9)*x
  let c := (x+16)*(x+1)*x
  let d := (x+4)*(x+1)*x
  let D := tenDiv (x+16)
  have all : D ∣ Nat.gcd a (Nat.gcd b (Nat.gcd c d)) := by
    simp [D,tenDiv,a,b,c,d]
  have ha := Nat.dvd_trans all (Nat.gcd_dvd_left _ _)
  have tail := Nat.dvd_trans all (Nat.gcd_dvd_right _ _)
  have hb := Nat.dvd_trans tail (Nat.gcd_dvd_left _ _)
  have last := Nat.dvd_trans tail (Nat.gcd_dvd_right _ _)
  have hc := Nat.dvd_trans last (Nat.gcd_dvd_left _ _)
  have hd := Nat.dvd_trans last (Nat.gcd_dvd_right _ _)
  have id : 5*a + 5*c = 2880 + (9*b + d) := by unfold a b c d; grind
  exact (Nat.dvd_add_iff_left (Nat.dvd_add (Nat.dvd_mul_left_of_dvd hb 9) hd)).mpr
    (id ▸ Nat.dvd_add (Nat.dvd_mul_left_of_dvd ha 5) (Nat.dvd_mul_left_of_dvd hc 5))

private theorem ten_reduce (n : Nat) :
    tenDiv (n+16) = tenDiv (n%2880+16) := by
  have step (x y z : Nat) :
      (n+x)*(n+y)*(n+z) % 2880 =
      (n%2880+x)*(n%2880+y)*(n%2880+z) % 2880 := by
    have f (x : Nat) : (n+x)%2880 = (n%2880+x)%2880 := by
      exact (Nat.mod_add_mod n 2880 x).symm
    rw [Nat.mul_mod,Nat.mul_mod (n+x),f x,f y,f z,
      ← Nat.mul_mod (n%2880+x) (n%2880+y),← Nat.mul_mod]
  have move (D : Nat) (dv : D ∣ 2880) (x y z : Nat) :
      D ∣ (n+x)*(n+y)*(n+z) ↔ D ∣ (n%2880+x)*(n%2880+y)*(n%2880+z) := by
    rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_mod_of_dvd _ dv,step,Nat.mod_mod_of_dvd _ dv,
        ← Nat.dvd_iff_mod_eq_zero]
  have iff (D : Nat) (dv : D ∣ 2880) : D ∣ tenDiv (n+16) ↔ D ∣ tenDiv (n%2880+16) := by
    have body (k : Nat) : tenDiv (k+16) = Nat.gcd ((k+16)*(k+9)*(k+4))
        (Nat.gcd ((k+16)*(k+9)*(k+0))
        (Nat.gcd ((k+16)*(k+1)*(k+0)) ((k+4)*(k+1)*(k+0)))) := by simp [tenDiv]
    rw [body,body]
    simp only [Nat.dvd_gcd_iff,move D dv]
  exact Nat.dvd_antisymm ((iff _ (tenDiv_dvd _ (by omega))).mp (Nat.dvd_refl _))
    ((iff _ (tenDiv_dvd _ (by omega))).mpr (Nat.dvd_refl _))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem ten_repeat (n : Nat) (hn : 16 ≤ n) : tenDiv (n+720) = tenDiv n := by
  have finite : ∀ i : Fin 2880,
      tenDiv ((i.val+720)%2880+16) = tenDiv (i.val+16) := by decide +kernel
  obtain ⟨x,rfl⟩ : ∃ x, n = x+16 := ⟨n-16,by omega⟩
  rw [show x+16+720 = x+720+16 by omega,ten_reduce (x+720),ten_reduce x]
  have h := finite ⟨x%2880,Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  rw [Nat.mod_add_mod] at h
  exact h

theorem ten_least (N t : Nat) (h : ∀ n, N ≤ n → tenDiv (n+t) = tenDiv n) : 720 ∣ t := by
  refine least_of_cover (fun n => tenDiv (n+16)) 720 [360,240,144]
    (by decide) ?_ ?_ ?_ N t ?_
  · intro n
    exact (congrArg tenDiv (show n+720+16 = n+16+720 by omega)).trans (ten_repeat _ (by omega))
  · have all : ∀ i : Fin 720, i.val ∣ 720 → ∃ s ∈ [360,240,144], i.val ∣ s := by decide +kernel
    exact fun d dv lt => all ⟨d,lt⟩ dv
  · intro s hs
    refine ⟨704,?_⟩
    simp at hs
    rcases hs with rfl|rfl|rfl <;> decide +kernel
  · intro n hn
    rw [Nat.add_right_comm]
    exact h _ (by omega)

theorem six_least (N t : Nat) (h : ∀ n, N ≤ n → sixFactor (n+t) = sixFactor n) :
    72 ∣ t := by
  refine least_of_cover (fun n => sixFactor (73+n)) 72 [36,24] (by decide) ?_ ?_ ?_ N t ?_
  · intro n
    rw [← Nat.add_assoc]
    exact six_repeat _ 1 (by omega)
  · have all : ∀ i : Fin 72, i.val ∣ 72 → ∃ s ∈ [36,24], i.val ∣ s := by decide +kernel
    exact fun d dv lt => all ⟨d,lt⟩ dv
  · intro s hs
    refine ⟨71,?_⟩
    simp at hs
    rcases hs with rfl|rfl <;> decide +kernel
  · intro n hn
    rw [← Nat.add_assoc]
    exact h _ (by omega)

end PrimeGeometry.Layers
