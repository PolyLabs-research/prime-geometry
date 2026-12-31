import SevenDefs

/-!
# Which cubic wins with seven twos?

The leading coefficients are the reciprocals of two periodic divisors.
A coarse period of 400 for the first divisor reduces to 200 by finite
comparison. A common period is therefore 2200. All residue checks here
use reduction in the kernel.
-/

namespace PrimeGeometry.Layers

/-- Clear the n-dependent factor from the first argument of the gcd. -/
private theorem denA_dvd (n : Nat) : denA n ∣ 80 * Nat.gcd n 10 := by
  let g := Nat.gcd n 10
  have left : denA n ∣ n * g := Nat.gcd_dvd_left _ _
  have right : denA n ∣ (2*n+80)*g := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right _ _) _
  rw [Nat.add_mul, Nat.mul_assoc] at right
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd left 2)).mpr right

private theorem denA_coarse (n k : Nat) : denA (n+400*k) = denA n := by
  let g := Nat.gcd n 10
  have same : Nat.gcd (n+400*k) 10 = g := by
    rw [show n+400*k = n+10*(40*k) by omega, Nat.gcd_add_mul_left_left]
  have first : denA (n+400*k) ∣ 80*g := by
    rw [← same]
    exact denA_dvd _
  have m : 80*g ∣ 800 :=
    Nat.mul_dvd_mul_left 80 (Nat.gcd_dvd_right n 10)
  refine bounded_gcd_eq ?_ ?_ first (denA_dvd n)
  · rw [same]
    change (n+400*k)*g % (80*g) = n*g % (80*g)
    refine Nat.mod_eq_mod_iff.mpr ⟨0,5*k,?_⟩
    rw [Nat.zero_mul, Nat.add_zero, Nat.add_mul]
    congr 1
    grind
  · refine Nat.mod_eq_mod_iff.mpr ⟨0,k*(800/(80*g)),?_⟩
    rw [Nat.mul_assoc k, Nat.div_mul_cancel m]
    omega

private theorem denA_repeat (n k : Nat) : denA (n+200*k) = denA n := by
  have half : ∀ i : Fin 400, denA (i.val + 200) = denA i.val := by decide +kernel
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ← ih]
    generalize n + 200*k = x
    have shape : x = x%400 + 400*(x/400) := (Nat.mod_add_div x 400).symm
    have reduce (r t : Nat) (hr : r < 400) : denA (r + 400*t + 200) = denA (r + 400*t) := by
      rw [show r + 400*t + 200 = r + 200 + 400*t by omega,denA_coarse,denA_coarse]
      exact half ⟨r,hr⟩
    rw [shape]
    exact reduce _ _ (Nat.mod_lt _ (by decide))

private theorem seven_shift (n k : Nat) :
    denA (n+2200*k) = denA n ∧ denB (n+2200*k) = denB n := by
  constructor
  · rw [show n+2200*k = n+200*(11*k) by omega,denA_repeat]
  · unfold denB
    rw [show n+2200*k+1 = n+1+4*(550*k) by omega, Nat.gcd_add_mul_left_left,
      show n+2200*k = n+110*(20*k) by omega, Nat.gcd_add_mul_left_left]

theorem seven_repeat (n : Nat) (_hn : 15 ≤ n) :
    denA (n+2200) = denA n ∧ denB (n+2200) = denB n :=
  seven_shift n 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem seven_dens (n : Nat) (_hn : 15 ≤ n) :
    (denA n < denB n ∨ (denB n < denA n ∧ 5 * denB n ≤ 4 * denA n)) ∧
    min (denA n) (denB n) ≤ 110 := by
  have block : ∀ i : Fin 2200,
      (denA i.val < denB i.val ∨
        (denB i.val < denA i.val ∧ 5 * denB i.val ≤ 4 * denA i.val)) ∧
      min (denA i.val) (denB i.val) ≤ 110 := by decide +kernel
  have shape : n = n%2200 + 2200*(n/2200) := (Nat.mod_add_div n 2200).symm
  rw [shape, (seven_shift _ _).1, (seven_shift _ _).2]
  exact block ⟨n%2200,Nat.mod_lt _ (by decide)⟩

/-- True identifies the 4+2+1 cubic. The second entry is its divisor
    or the divisor of the other cubic if that one wins. -/
def sevenBranch (n : Nat) : Bool × Nat :=
  (decide (denA n < denB n), min (denA n) (denB n))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem seven_frequencies :
    let branches := (List.range 2200).map sevenBranch
    branches.countP Prod.fst = 1158 ∧
    branches.countP (fun v => !v.1) = 1042 ∧
    branches.eraseDups.length = 14 := by decide +kernel

/- The winning partition repeats twice as often as the full pair
    consisting of partition and divisor. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem seven_choice_repeat (n : Nat) :
    denA (n+1100) < denB (n+1100) ↔ denA n < denB n := by
  have block : ∀ i : Fin 2200, denA (i.val+1100) < denB (i.val+1100) ↔
      denA i.val < denB i.val := by decide +kernel
  let r := n % 2200
  let k := n / 2200
  have shape : n = r + 2200*k := (Nat.mod_add_div n 2200).symm
  rw [shape, show r + 2200*k + 1100 = r + 1100 + 2200*k by omega,
    (seven_shift _ _).1, (seven_shift _ _).2,
    (seven_shift _ _).1, (seven_shift _ _).2]
  exact block ⟨r,Nat.mod_lt _ (by decide)⟩

theorem seven_branch_repeat (n : Nat) : sevenBranch (n+2200) = sevenBranch n := by
  rw [sevenBranch, (seven_shift n 1).1, (seven_shift n 1).2]
  rfl

private theorem remove_periods {α : Type} (f : Nat → α) (P : Nat) (pos : 0 < P)
    (rep : ∀ n, f (n+P) = f n) (N p : Nat) (h : ∀ n, N ≤ n → f (n+p) = f n)
    (r : Nat) : f (r + p % P) = f r := by
  have mult (x k : Nat) : f (x+P*k) = f x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc,rep,ih]
  have big := h (r+P*N) (Nat.le_trans (Nat.le_mul_of_pos_left N pos) (Nat.le_add_left _ _))
  have eq : r+P*N+p = r+p%P + P*(N+p/P) := by
    rw [Nat.mul_add]
    have := Nat.mod_add_div p P
    omega
  rw [eq,mult,mult] at big
  exact big

/- Two sample widths distinguish the full period from all smaller shifts,
   even if the proposed repetition is only assumed eventually. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem seven_branch_least (N p : Nat) (h : ∀ n, N ≤ n → sevenBranch (n+p) = sevenBranch n) :
    2200 ∣ p := by
  have test : ∀ i : Fin 2200, sevenBranch (110+i.val) = sevenBranch 110 →
      sevenBranch (0+i.val) = sevenBranch 0 → i.val = 0 := by decide +kernel
  have agree := remove_periods _ 2200 (by decide) seven_branch_repeat N p h
  exact Nat.dvd_iff_mod_eq_zero.mpr
    (test ⟨p%2200,Nat.mod_lt _ (by decide)⟩ (agree 110) (agree 0))

/- Four widths distinguish the winning partition under all smaller shifts. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem seven_choice_least (N p : Nat)
    (h : ∀ n, N ≤ n → (denA (n+p) < denB (n+p) ↔ denA n < denB n)) : 1100 ∣ p := by
  let f := fun n => (sevenBranch n).1
  have rep (n : Nat) : f (n+1100) = f n := by simp only [f,sevenBranch,seven_choice_repeat n]
  have again (n : Nat) (hn : N ≤ n) : f (n+p) = f n := by simp only [f,sevenBranch,h n hn]
  have test : ∀ i : Fin 1100, f (2+i.val) = f 2 → f (85+i.val) = f 85 →
      f (352+i.val) = f 352 → f (660+i.val) = f 660 → i.val = 0 := by
    unfold f
    decide +kernel
  have agree := remove_periods _ 1100 (by decide) rep N p again
  exact Nat.dvd_iff_mod_eq_zero.mpr
    (test ⟨p%1100,Nat.mod_lt _ (by decide)⟩ (agree 2) (agree 85) (agree 352) (agree 660))

end PrimeGeometry.Layers
