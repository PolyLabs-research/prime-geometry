import QuasiPeriod
import QuasiPolynomial

/-!
# Polynomial curves for a single partition

Write the total width as an offset plus x. Once the offset is at least
twice the budget, the changes of variable in the raw recurrence are
additions of natural constants. Both raw statistics are polynomials in x.
-/

namespace PrimeGeometry.Layers

/-- With an adequate offset no subtraction on the variable is needed. -/
theorem raw_poly (u : Nat) (cs : List Nat) (large : 2*cs.sum ≤ u) :
    NatPoly (fun x => (raw (u+x) cs).1) ∧ NatPoly (fun x => (raw (u+x) cs).2) := by
  induction cs generalizing u with
  | nil => exact ⟨.const 1,.const 0⟩
  | cons H cs ih =>
    rw [List.sum_cons] at large
    let v := u+1-2*H
    have shift : ∀ x, u+x+1-2*H = v+x := by intro x; unfold v; omega
    obtain ⟨L,R⟩ := ih v (by unfold v; omega)
    have z : NatPoly (fun x => if H - cs.headD 0 = 0 then 1 else v+x) := by
      by_cases eq : H - cs.headD 0 = 0
      · simp only [eq,↓reduceIte]
        exact .const 1
      · simp only [eq,↓reduceIte]
        exact .add (.const v) .var
    have I := (z.mul R).add ((NatPoly.const (H - cs.headD 0)).mul L)
    simp only [raw,shift]
    exact ⟨(z.mul L).add ((NatPoly.const 2).mul I),I⟩

/-- For a fixed residue, calculate the divisor at the first width in
    that class. It divides the polynomial at every width in the class. -/
theorem partition_curve (b : Nat) (cs : List Nat) (p : Partition cs) (sum : cs.sum = b)
    (r : Nat) (hr : r < growthMod b) :
    let u := 2*b+1
    0 < turnFactor (u+r) cs ∧ NatPoly (fun x => (raw (u+x) cs).1) ∧
    ∀ x, x % growthMod b = r →
      (raw (u+x) cs).1 = turnFactor (u+r) cs * fullPeriod (u+x) cs := by
  let u := 2*b+1
  have large (x : Nat) : 2*cs.sum < u+x := by unfold u; omega
  refine ⟨(raw_turn _ _ p (large r)).1,(raw_poly u cs (by unfold u; omega)).1,?_⟩
  intro x hx
  have e : (u+x) % growthMod b = (u+r) % growthMod b := by
    rw [Nat.add_mod u x,Nat.add_mod u r,hx,Nat.mod_eq_of_lt hr]
  rw [(raw_turn _ _ p (large x)).2,
    (factors_mod _ _ b cs p (by omega) (large x) (large r) e).2]

end PrimeGeometry.Layers
