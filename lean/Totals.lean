import Expansion

/-!
# Counting insertions over one common period

Over P visits of the shorter walk the mandatory insertions come from
descents, and the extra insertions come from the successive gap counts.
The period P need not be a multiple of the pattern width.
-/

namespace PrimeGeometry.Layers
open PrimeGeometry.Stride PrimeGeometry.Patterns

/-- Sum the weights seen before each of k successive steps. -/
def total {α : Type} (f : α → α) (w : α → Nat) : Nat → α → Nat
  | 0, _ => 0
  | k+1, x => w x + total f w k (f x)

theorem total_add {α : Type} (f : α → α) (w : α → Nat) (k l : Nat) (x : α) :
    total f w (k+l) x = total f w k x + total f w l (run f k x) := by
  induction k generalizing x with
  | zero => simp [run, total]
  | succ k ih => rw [Nat.succ_add, total, total, run, ih, Nat.add_assoc]

/-- A cyclic change of origin preserves the sum over a full period. -/
theorem total_shift {α : Type} (f : α → α) (w : α → Nat) {L : Nat} {x : α}
    (h : run f L x = x) (i : Nat) : total f w L (run f i x) = total f w L x := by
  have e := congrArg (fun n => total f w n x) (Nat.add_comm i L)
  rw [total_add, total_add, h] at e
  omega

theorem total_repeat {α : Type} (f : α → α) (w : α → Nat) {L : Nat} {x : α}
    (h : run f L x = x) (q : Nat) : total f w (q*L) x = q * total f w L x := by
  induction q with
  | zero => simp [total]
  | succ q ih =>
    rw [Nat.succ_mul, Nat.add_comm (q*L), total_add, h, ih, Nat.succ_mul, Nat.add_comm]

private theorem prefix_sum (a b : List Nat) :
    total rot (·.headD 0) a.length (a ++ b) = a.sum := by
  induction a generalizing b with
  | nil => rfl
  | cons x a ih =>
    rw [List.length_cons, List.cons_append, total, List.sum_cons]
    change x + total rot (·.headD 0) a.length ((a ++ b) ++ [x]) = _
    rw [List.append_assoc, ih]

/-- Read P*h gaps in two ways. There are P full widths, or h periods.
    This equality also proves that the division by h is exact. -/
theorem extra_total_mul (m : List Nat) (P : Nat) (hm : run rot P m = m) :
    total rot (·.headD 0) P m * m.length = P * m.sum := by
  have width : total rot (·.headD 0) m.length m = m.sum := by
    simpa using prefix_sum m []
  rw [Nat.mul_comm, ← total_repeat rot _ hm, Nat.mul_comm m.length,
    total_repeat rot _ (run_rot_length m), width]

theorem split_total (p : Phase) (P : Nat) :
    total advance inserts P p =
      total step edge P p.1 + total rot (·.headD 0) P p.2 := by
  induction P generalizing p with
  | zero => rfl
  | succ P ih =>
    rw [total, total, total, ih]
    simp only [advance, inserts]
    omega

/-- The I in the lift from P shorter visits to P + 2*I visits. -/
theorem insert_total (p : Phase) (L P : Nat) (len : 0 < p.2.length) (hl : 0 < L)
    (dv : L ∣ P) (hq : run step L p.1 = p.1) (hm : run rot P p.2 = p.2) :
    total advance inserts P p =
      (P / L) * total step edge L p.1 + (P * p.2.sum) / p.2.length := by
  obtain ⟨q, rfl⟩ := dv
  rw [split_total, Nat.mul_comm L q, total_repeat step _ hq, Nat.mul_div_cancel q hl]
  rw [Nat.mul_comm L q] at hm
  rw [← extra_total_mul p.2 _ hm, Nat.mul_div_cancel _ len]

end PrimeGeometry.Layers
