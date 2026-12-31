import Growth
import GrowthStair
import GrowthSix
import SixOthers

/-!
# The last upset at six twos

For n ≥ 10, two explicit turn periods suffice. The 5+1 partition wins
at exactly seven widths. The 3+2+1 partition wins at every other width.
The last exception occurs at n = 72.
-/

namespace PrimeGeometry.Layers

def cubic (n : Nat) :=
  (n * (n-1) * (n-9) + 72) / (Nat.gcd (n-5) 4 * Nat.gcd n 72)

def quadratic (n : Nat) :=
  ((n+1)*(n+1) - 8) / (Nat.gcd (n-3) 4 * Nat.gcd n 7)

def exceptions : List Nat := [10,12,16,18,24,36,72]

def sixMax (n : Nat) := if n ∈ exceptions then quadratic n else cubic n

theorem cubic_eq (n : Nat) (hn : 10 ≤ n) :
    cubic n = turnPeriod n (census n [(3,n-5),(2,n-8),(1,n-9)]) :=
  Nat.div_eq_of_eq_mul_left
    (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (by decide)) (Nat.gcd_pos_of_pos_right _ (by decide)))
    (six_cubic n hn).symm

theorem quadratic_eq (n : Nat) (hn : 10 ≤ n) :
    quadratic n = turnPeriod n (census n [(2,n-3),(1,1),(1,1),(1,1),(1,n-7)]) :=
  Nat.div_eq_of_eq_mul_left
    (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (by decide)) (Nat.gcd_pos_of_pos_right _ (by decide)))
    (six_rival n hn).symm

/-- The two common divisors in the cubic are coprime. The denominator
    always divides 72, even at widths where both factors exceed one. -/
theorem cubic_divisor (n : Nat) (hn : 10 ≤ n) :
    Nat.gcd (n-5) 4 * Nat.gcd n 72 ∣ 72 := by
  have cop : Nat.gcd n (Nat.gcd (n-5) 4) = 1 := by
    rw [← Nat.gcd_assoc, Nat.gcd_self_sub_right (show 5 ≤ n by omega),
      Nat.gcd_assoc, show Nat.gcd 5 4 = 1 by decide, Nat.gcd_one_right]
  have c : Nat.Coprime (Nat.gcd (n-5) 4) (Nat.gcd n 72) := by
    have h := Nat.gcd_dvd_gcd_of_dvd_right (Nat.gcd (n-5) 4) (Nat.gcd_dvd_left n 72)
    rw [Nat.gcd_comm _ n,cop] at h
    exact Nat.eq_one_of_dvd_one h
  exact c.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_trans (Nat.gcd_dvd_right _ 4) (by decide)) (Nat.gcd_dvd_right n 72)

private theorem dominates (n : Nat) (hn : 84 ≤ n) :
    (n+1)*(n+1) - 8 < cubic n := by
  have hd := Nat.le_of_dvd (by decide) (cubic_divisor n (by omega))
  have eq := six_cubic n (by omega)
  rw [← cubic_eq n (by omega)] at eq
  have hi := Nat.mul_le_mul_left (cubic n) hd
  rw [eq] at hi
  suffices 72 * ((n+1)*(n+1)) < n * (n-1) * (n-9) + 72 by omega
  obtain ⟨x,rfl⟩ : ∃ x, n = x+84 := ⟨n-84,by omega⟩
  rw [show x+84-1 = x+83 by omega,show x+84-9 = x+75 by omega]
  grind

/-- Beyond the polynomial comparison threshold only the cubic wins.
    Below it we need 74 evaluations of the two formulas. -/
theorem six_comparison (n : Nat) (hn : 10 ≤ n) :
    n*(n-1)-8 < sixMax n ∧
    (if n ∈ exceptions then cubic n < quadratic n else quadratic n < cubic n) := by
  by_cases large : 84 ≤ n
  · have he : n ∉ exceptions := by simp [exceptions]; omega
    have quad : quadratic n ≤ (n+1)*(n+1)-8 := Nat.div_le_self _ _
    have rest := Nat.mul_le_mul (show n ≤ n+1 by omega) (show n-1 ≤ n+1 by omega)
    simp only [sixMax, ite_eq_right he]
    have := dominates n large
    omega
  · have small : ∀ i : Fin 74, let m := i.val + 10
        m*(m-1)-8 < sixMax m ∧
        (if m ∈ exceptions then cubic m < quadratic m else quadratic m < cubic m) := by decide +kernel
    have h := small ⟨n-10,by omega⟩
    dsimp only at h
    rw [Nat.sub_add_cancel hn] at h
    exact h

/-- The larger of the two attainable periods is the maximum.
    We also cover the unblocked words at n = 10 or 11. -/
theorem six_longest (n : Nat) (hn : 10 ≤ n) : Longest n 6 (sixMax n) := by
  obtain ⟨rest,better⟩ := six_comparison n hn
  have win : sixMax n = max (cubic n) (quadratic n) := by
    unfold sixMax
    split at better
    next e => rw [ite_eq_left e,Nat.max_eq_right (Nat.le_of_lt better)]
    next e => rw [ite_eq_right e,Nat.max_eq_left (Nat.le_of_lt better)]
  constructor
  · unfold sixMax
    split
    · rw [quadratic_eq _ hn]
      exact rival_exists _ hn
    · rw [cubic_eq _ hn]
      exact stair_exists _ hn
  · rintro t ⟨w,hw,per⟩
    cases block : hasBlock 6 w with
    | false =>
      obtain ⟨len,ok⟩ := (Examples.mem_starts n 6 w).mp hw
      have hlen : 0 < w.length := by omega
      have un := ((no_block_iff _ _ hlen).mp block).period hlen
      rw [init_budget _ _ ok] at un
      have eq := exact_unique per (show Exact 6 2 w from ⟨by decide,un⟩)
      have := Nat.mul_le_mul hn (show 9 ≤ n-1 by omega)
      omega
    | true =>
      obtain ⟨a,ha,sum,f⟩ := blocked_label n 6 (by omega) w (List.mem_filter.mpr ⟨hw,block⟩)
      obtain ⟨rs,_,len,_,cov,_⟩ := visit_multiplicity n a ha
      obtain ⟨r,hr,_⟩ := cov _ f
      have pos : 0 < (census n a).cycles := len ▸ List.length_pos_of_mem hr
      have h := family_word ((mem_labels n 6 a).mpr ⟨ha,sum⟩) f
      rw [exact_unique per h.2]
      by_cases hs : columns a = [3,2,1]
      · rw [stair_forced hn ha pos hs,← cubic_eq _ hn,win]
        exact Nat.le_max_left _ _
      by_cases hq : columns a = [2,1,1,1,1]
      · rw [rival_forced hn ha pos hq,← quadratic_eq _ hn,win]
        exact Nat.le_max_right _ _
      exact Nat.le_trans (others_bound n a hn ha pos sum hs hq) (Nat.le_of_lt rest)

theorem cubic_from_73 (n : Nat) (hn : 73 ≤ n) : Longest n 6 (cubic n) := by
  have out : n ∉ exceptions := by simp [exceptions]; omega
  simpa only [sixMax, ite_eq_right out] using six_longest n (by omega)

theorem last_exception :
    Longest 72 6 5321 ∧ cubic 72 = 4474 ∧ Longest 73 6 84114 := by
  exact ⟨six_longest 72 (by decide), by decide, cubic_from_73 73 (by decide)⟩

/-- The denominator of the cubic, on each residue class of widths. -/
def sixFactor (n : Nat) := Nat.gcd (n-5) 4 * Nat.gcd n 72

theorem six_repeat (n k : Nat) (hn : 5 ≤ n) :
    sixFactor (n+72*k) = sixFactor n := by
  have shift : n+72*k-5 = n-5 + 4*(18*k) := by omega
  rw [sixFactor,shift,Nat.gcd_add_mul_left_left,Nat.gcd_add_mul_left_left,sixFactor]

/-- Nine different leading coefficients occur. The slowest occurs
    once and the fastest 24 times per block of 72 widths. -/
theorem six_frequencies :
    let ds := (List.range 72).map (fun i => sixFactor (73+i))
    [2,4,6,8,12,18,24,36,72].map (fun d => ds.count d) = [24,18,8,6,6,4,2,3,1] := by
  decide +kernel

theorem six_range (n : Nat) (hn : 73 ≤ n) :
    2 ≤ sixFactor n ∧ sixFactor n ≤ 72 := by
  have lo : ∀ i : Fin 72, 2 ≤ sixFactor (73+i.val) := by decide +kernel
  let k := (n-73)/72
  let r := (n-73)%72
  have hr : r < 72 := Nat.mod_lt _ (by decide)
  have form : n = 73+r+72*k := by unfold r k; omega
  refine ⟨?_,Nat.le_of_dvd (by decide) (cubic_divisor _ (by omega))⟩
  rw [form,six_repeat _ _ (by omega)]
  exact lo ⟨r,hr⟩

/-- Arbitrarily far out, both extreme divisors still occur. -/
theorem six_extremes (k : Nat) :
    sixFactor (74+72*k) = 2 ∧ sixFactor (144+72*k) = 72 := by
  rw [six_repeat _ _ (by decide),six_repeat _ _ (by decide)]
  decide +kernel

end PrimeGeometry.Layers
