import QuasiCongruence
import QuasiFactor

/-!
# Every partition has a periodic divisor

At a fixed budget the stride gcd at each reduced width is bounded. In a
full spacing label each active layer divides the raw statistics by just
that gcd at the next width. The complete divisor is therefore bounded
independently of the original width. A common multiple of the possible
divisors suffices to make every division repeat.
-/

namespace PrimeGeometry.Layers

/-- One common multiple, chosen for existence rather than size. -/
private def common : Nat → Nat
  | 0 => 1
  | i+1 => common i * (i+1)

private theorem common_pos (i : Nat) : 0 < common i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih => exact Nat.mul_pos ih (Nat.succ_pos _)

private theorem dvd_common {i j : Nat} (pos : 0 < j) (le : j ≤ i) : j ∣ common i := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [common]
    by_cases eq : j = i+1
    · rw [eq]; exact Nat.dvd_mul_left _ _
    exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

def growthMod (b : Nat) := common (((2*b+1)^b)^(b+1))

theorem growthMod_pos (b : Nat) : 0 < growthMod b := common_pos _

def fullPeriod (n : Nat) (cs : List Nat) := turnPeriod n (census n (fullLabel n cs))

/-- Include the last division, from visits to whole turns. -/
def turnFactor (n : Nat) (cs : List Nat) :=
  visitFactor n cs * Nat.gcd n (census n (fullLabel n cs)).period

private theorem admissible_full (n : Nat) (cs : List Nat) (p : Partition cs)
    (large : 2*cs.sum < n) :
    Valid n (fullLabel n cs) ∧ 0 < (census n (fullLabel n cs)).cycles := by
  obtain ⟨a,v,rfl,pos⟩ := (admissible n cs).mpr ⟨p,by omega⟩
  obtain ⟨vf,_,pf,_⟩ := full_max n a v pos
  exact ⟨vf,pf⟩

theorem raw_turn (n : Nat) (cs : List Nat) (p : Partition cs) (large : 2*cs.sum < n) :
    0 < turnFactor n cs ∧ (raw n cs).1 = turnFactor n cs * fullPeriod n cs := by
  obtain ⟨v,pos⟩ := admissible_full _ _ p large
  obtain ⟨pd,h,_⟩ := raw_full n cs v pos
  refine ⟨Nat.mul_pos pd (Nat.gcd_pos_of_pos_left _ (by omega)),?_⟩
  rw [fullPeriod,turnFactor,turnPeriod,Nat.mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),h]

private theorem part_tail {H : Nat} {cs : List Nat} (p : Partition (H :: cs)) :
    Partition cs := ⟨fun x hx => p.1 x (.tail _ hx), (List.pairwise_cons.mp p.2).2⟩

private theorem next_factor (n H : Nat) (cs : List Nat) :
    visitFactor n (H::cs) = if cs.headD 0 < H then turnFactor (n+1-2*H) cs
      else visitFactor (n+1-2*H) cs := by
  rw [visitFactor]
  by_cases lt : cs.headD 0 < H <;> simp only [lt, ↓reduceIte,turnFactor,Nat.gcd_one_left,Nat.mul_one]

private theorem factor_limits (n b : Nat) (cs : List Nat) (p : Partition cs)
    (le : cs.sum ≤ b) (large : 2*cs.sum < n) :
    visitFactor n cs ≤ ((2*b+1)^b)^cs.sum ∧
    turnFactor n cs ≤ ((2*b+1)^b)^(cs.sum+1) := by
  induction cs generalizing n with
  | nil =>
    simp only [turnFactor,visitFactor,fullLabel,census,Nat.gcd_one_right,
      List.sum_nil,Nat.pow_zero,Nat.one_mul,Nat.zero_add,Nat.pow_one]
    exact ⟨Nat.le_refl _, Nat.pow_pos (by omega)⟩
  | cons H cs ih =>
    have ph := p.1 H (.head _)
    obtain ⟨v,pos⟩ := admissible_full _ _ p large
    have gd := factor_bound n b _ v pos le
    rw [List.sum_cons] at le large
    obtain ⟨small,big⟩ := ih (n+1-2*H) (part_tail p) (by omega) (by omega)
    have hp : 0 < (2*b+1)^b := Nat.pow_pos (by omega)
    have vf : visitFactor n (H::cs) ≤ ((2*b+1)^b)^(H+cs.sum) := by
      rw [next_factor]
      split
      · exact Nat.le_trans big (Nat.pow_le_pow_right hp (by omega))
      · exact Nat.le_trans small (Nat.pow_le_pow_right hp (by omega))
    rw [List.sum_cons, Nat.pow_succ _ (H + cs.sum)]
    exact ⟨vf,Nat.mul_le_mul vf gd⟩

theorem turnFactor_dvd (n b : Nat) (cs : List Nat) (p : Partition cs)
    (le : cs.sum ≤ b) (large : 2*cs.sum < n) : turnFactor n cs ∣ growthMod b := by
  apply dvd_common (raw_turn _ _ p large).1
  exact Nat.le_trans (factor_limits n b cs p le large).2
    (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega))

private theorem sub_mod {n m k : Nat} (H : Nat) (hn : 2*H ≤ n) (hm : 2*H ≤ m)
    (e : n % k = m % k) : (n+1-2*H) % k = (m+1-2*H) % k := by
  obtain ⟨i,j,eq⟩ := Nat.mod_eq_mod_iff.mp e
  exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩

/-- The same modulus works for all partitions at this budget, at all
    widths greater than twice the budget. -/
theorem factors_mod (n m b : Nat) (cs : List Nat) (p : Partition cs)
    (le : cs.sum ≤ b) (hn : 2*cs.sum < n) (hm : 2*cs.sum < m)
    (e : n % growthMod b = m % growthMod b) :
    visitFactor n cs = visitFactor m cs ∧ turnFactor n cs = turnFactor m cs := by
  induction cs generalizing n m with
  | nil => simp [turnFactor,visitFactor,fullLabel,census]
  | cons H cs ih =>
    have vn : visitFactor n (H::cs) = visitFactor m (H::cs) := by
      rw [next_factor,next_factor]
      rw [List.sum_cons] at le hn hm
      have eq := sub_mod H (by omega : 2*H ≤ n) (by omega : 2*H ≤ m) e
      have both := ih _ _ (part_tail p) (by omega) (by omega) (by omega) eq
      split
      · exact both.2
      · exact both.1
    refine ⟨vn,?_⟩
    obtain ⟨av,ap⟩ := admissible_full _ _ p hn
    obtain ⟨bv,bp⟩ := admissible_full _ _ p hm
    obtain ⟨d,ra,_⟩ := raw_full n _ av ap
    obtain ⟨_,rb,_⟩ := raw_full m _ bv bp
    have da := turnFactor_dvd n b _ p le hn
    have db := turnFactor_dvd m b _ p le hm
    unfold turnFactor at da db ⊢
    rw [← vn] at rb db ⊢
    have eq := gcd_step_mod d (show _ ∣ (raw n (H::cs)).1 from ⟨_,ra⟩)
      (show _ ∣ (raw m (H::cs)).1 from ⟨_,rb⟩) e
      (raw_mod _ (by omega) (by omega) e)
    rw [ra,rb,Nat.mul_div_cancel_left _ d,Nat.mul_div_cancel_left _ d] at eq
    rw [eq da db]

end PrimeGeometry.Layers
