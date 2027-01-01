import Std

/-!
# Discrete prices for a list of shifts

All subtractions here are in the natural numbers, so they take the
positive part. The scalar identity sums over the levels 1 through m-1.
-/

namespace PrimeGeometry.Squares.CentrePrice

/-- At one shift, the price is a constant plus a weighted sum of
    excesses above successive positive thresholds. -/
theorem price (m t : Nat) (pos : 1 ≤ m) :
    (m-t)^2 + (2*m-1)*t =
      m^2 + 2*((List.range' 1 (m-1)).map (fun j => t-j)).sum + (t-m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      cases t with
      | zero => rfl
      | succ t => simp [Nat.add_comm]
    | succ n =>
      specialize ih (by omega)
      rw [show n+1+1-1 = n+1 by omega, List.range'_1_concat, List.map_append,
          List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          show 1+n = n+1 by omega]
      rw [show n+1-1 = n by omega] at ih
      have gap : (2*(n+1+1)-1)*t = (2*(n+1)-1)*t + 2*t := by
        rw [show 2*(n+1+1)-1 = (2*(n+1)-1)+2 by omega, Nat.add_mul]
      have sq (a : Nat) : (a+1)^2 = a^2+2*a+1 := by grind
      rw [gap, sq (n+1)]
      by_cases lo : t ≤ n+1
      · rw [show n+1+1-t = (n+1-t)+1 by omega, sq (n+1-t)]
        omega
      · rw [show n+1+1-t = 0 by omega]
        rw [show n+1-t = 0 by omega] at ih
        omega

/-- Total excess above level j. -/
def excess (ts : List Nat) (j : Nat) := (ts.map (fun t => t-j)).sum

private theorem sum_cons (js : List Nat) (t : Nat) (ts : List Nat) :
    (js.map (excess (t::ts))).sum =
      (js.map (fun j => t-j)).sum + (js.map (excess ts)).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have eq : excess (t::ts) j = (t-j)+excess ts j := rfl
    simp only [List.map_cons,List.sum_cons,eq,ih]
    omega

/-- The price identity summed over a finite list, with the order of
    summation exchanged to collect each threshold separately. -/
theorem total_price (m : Nat) (ts : List Nat) (pos : 1 ≤ m) :
    (ts.map (fun t => (m-t)^2)).sum + (2*m-1)*ts.sum =
      ts.length*m^2 + 2*((List.range' 1 (m-1)).map (excess ts)).sum + excess ts m := by
  induction ts with
  | nil =>
    have empty (js : List Nat) : (js.map (excess [])).sum = 0 := by
      induction js with
      | nil => rfl
      | cons a js ih => rw [List.map_cons,List.sum_cons,ih]; rfl
    simp [empty,show excess [] m = 0 by rfl]
  | cons t ts ih =>
    have eq : excess (t::ts) m = (t-m)+excess ts m := rfl
    rw [List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,
        Nat.succ_mul ts.length (m^2),Nat.mul_add (2*m-1),sum_cons,eq]
    have p := price m t pos
    omega

/-- The second difference of total excess recovers the multiplicity
    of every positive shift. -/
theorem second_difference (ts : List Nat) (j : Nat) :
    excess ts j + excess ts (j+2) = 2*excess ts (j+1) + ts.count (j+1) := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    have eq (m : Nat) : excess (a::ts) m = (a-m)+excess ts m := rfl
    simp only [eq,List.count_cons,beq_iff_eq]
    split <;> omega

end PrimeGeometry.Squares.CentrePrice
