import GrowthRaw

/-!
# A uniform upper bound with leading coefficient one

The scale identity gives h L' = n P + D' at each lift. With a positive
number of marks we have P ≤ h L and D' ≤ h D. Without marks the two
multipliers are one. This controls the leading term without multiplying
a new constant into the estimate at every layer.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Patterns

private theorem rescale {h n H P I D : Nat}
    (width : n+1 = h+2*H) (bal : 2*n*I + (P+2*I) = 2*H*(P+2*I) + D) :
    h*(P+2*I) = n*P + D := by
  grind

/-- At a drop, the new period is at most n times the old period
    plus the old scale. -/
private theorem at_drop {h n P L U D E : Nat} (hh : 0 < h)
    (sync : P ≤ L*h) (scale_le : E ≤ D*h) (eq : h*U = n*P + E) :
    U ≤ n*L + D := by
  apply Nat.le_of_mul_le_mul_left _ hh
  rw [eq,Nat.mul_comm h,Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ sync) scale_le

private theorem add_degree {h n t k L U D : Nat}
    (le : h ≤ n) (old : L ≤ (h+t)*h^k) (small : D ≤ h^(k+1)) (step : U ≤ n*L+D) :
    U ≤ (n+(t+1))*n^(k+1) := by
  have bound := Nat.le_trans old (Nat.mul_le_mul (Nat.add_le_add_right le t)
    (Nat.pow_le_pow_left le k))
  calc
    _ ≤ n*((n+t)*n^k) + n^(k+1) := Nat.le_trans step
      (Nat.add_le_add (Nat.mul_le_mul_left _ bound) (Nat.le_trans small (Nat.pow_le_pow_left le _)))
    _ = _ := by rw [Nat.pow_succ]; grind

private theorem same_degree {h n t k L U D : Nat}
    (hh : 0 < h) (le : h ≤ n) (old : L ≤ (h+t)*h^(k+1))
    (small : D ≤ h^(k+2)) (step : h*U = n*L+D) :
    U ≤ (n+(t+1))*n^(k+1) := by
  have bound : L ≤ (n+t)*n^k*h := by
    rw [Nat.pow_succ, ← Nat.mul_assoc] at old
    exact Nat.le_trans old (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.add_le_add_right le t) (Nat.pow_le_pow_left le _)))
  have ds : D ≤ n^(k+1)*h := by
    rw [Nat.pow_succ] at small
    exact Nat.le_trans small (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _))
  apply Nat.le_of_mul_le_mul_left _ hh
  calc
    _ ≤ n*((n+t)*n^k*h) + n^(k+1)*h := by
      rw [step]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ bound) ds
    _ = _ := by rw [Nat.pow_succ]; grind

/-- At degree one all column heights coincide. Tracking descents here
    gives the exact increment bound at the last repeated height. -/
private structure Estimate (n : Nat) (a : Label) : Prop where
  blocks : scale n a ≤ n ^ degree a
  period : ∀ k, degree a = k+1 → (census n a).period ≤ (n+a.length)*n^k
  linear : degree a = 1 → (census n a).descents ≤ top a
  empty : degree a = 0 → a = []

private theorem estimate (n : Nat) (a : Label) (ha : Valid n a)
    (pos : 0 < (census n a).cycles) : Estimate n a := by
  induction a generalizing n with
  | nil => constructor <;> simp [scale,degree]
  | cons p a ih =>
    obtain ⟨H,d⟩ := p
    let h := n+1-2*H
    let s := census h a
    let P := Nat.lcm s.period d
    let r := (H,d) :: a
    have bal := (scale_spec n r ha pos).2.2
    obtain ⟨high,room,order,div,tail⟩ := ha
    have hh : 0 < h := Nat.sub_pos_of_lt room
    have le : h ≤ n := by unfold h; omega
    have width : n+1 = h+2*H := (Nat.sub_add_cancel (Nat.le_of_lt room)).symm
    have hp : 0 < s.period := census_pos h a tail
    have old := ih _ tail (shorter_cycles n H d a pos)
    have eq : h*(census n r).period = n*P + scale n r := by
      rw [show r = (H,d)::a from rfl,census] at bal ⊢
      exact rescale width bal
    have inc : r.length = a.length+1 := rfl
    have bs := old.blocks
    change Estimate n r
    by_cases drop : top a < H
    · have deg : degree r = degree a + 1 := by simp [r,degree,drop]
      have sync : P ≤ s.period*h := Nat.le_trans
        (Nat.lcm_le_mul hp (Nat.pos_of_dvd_of_pos div hh))
        (Nat.mul_le_mul_left _ (Nat.le_of_dvd hh div))
      have ds : scale n r ≤ scale h a*h :=
        Nat.mul_le_mul_left _ (Nat.div_le_of_le_mul sync)
      have step := at_drop hh sync ds eq
      constructor
      · rw [deg,Nat.pow_succ]
        exact Nat.le_trans ds (Nat.mul_le_mul (Nat.le_trans bs (Nat.pow_le_pow_left le _)) le)
      · intro k e
        rw [deg] at e
        have ka := Nat.succ.inj e
        rw [inc,← ka]
        cases u : degree a with
        | zero =>
          have nil := old.empty u
          have l : s.period = 1 := by unfold s; rw [nil]; rfl
          rw [l,Nat.mul_one] at step
          rw [u,Nat.pow_zero] at bs
          change scale h a ≤ 1 at bs
          rw [Nat.pow_zero,Nat.mul_one]
          omega
        | succ j =>
          rw [u] at bs
          exact add_degree le (old.period j u) bs step
      · intro e
        rw [deg] at e
        have nil := old.empty (by omega)
        have zero : s.descents = 0 := by unfold s; rw [nil]; rfl
        have one : s.period = 1 := by unfold s; rw [nil]; rfl
        rw [one,Nat.one_mul] at sync
        change P/s.period*s.descents + P*(H-top a)/h ≤ H
        rw [zero,Nat.mul_zero,Nat.zero_add]
        exact Nat.div_le_of_le_mul (Nat.mul_le_mul sync (Nat.sub_le _ _))
      · intro e
        omega
    · have equal : H = top a := by omega
      have deg : degree r = degree a := by simp [r,degree,drop]
      have notnil : degree a ≠ 0 := by
        intro hz
        rw [old.empty hz] at equal
        change H = 0 at equal
        omega
      have hm : H - top a = 0 := by omega
      rw [census] at pos
      have count : 0 < indexedCount h (H-top a) d :=
        Nat.pos_of_mul_pos_left (Nat.pos_of_div_pos (Nat.pos_of_mul_pos_left pos))
      rw [hm] at count
      have one := zero_gap_period h d hh div count
      have same : P = s.period := by unfold P; rw [one,Nat.lcm_one_right]
      have ds : scale n r = scale h a := by
        change scale h a * (P / s.period) = _
        rw [same,Nat.div_self hp,Nat.mul_one]
      have des : (census n r).descents = s.descents := by
        change P/s.period*s.descents + P*(H-top a)/h = _
        rw [same,Nat.div_self hp,hm]
        simp
      rw [same,ds] at eq
      constructor
      · rw [ds,deg]
        exact Nat.le_trans bs (Nat.pow_le_pow_left le _)
      · intro k e
        rw [deg] at e
        rw [inc]
        cases k with
        | zero =>
          have l : s.period ≤ (h+a.length)*h^0 := old.period _ e
          have dsc : s.descents ≤ top a := old.linear e
          change P + 2*(census n r).descents ≤ _
          rw [same,des,Nat.pow_zero,Nat.mul_one]
          rw [Nat.pow_zero,Nat.mul_one] at l
          omega
        | succ j =>
          rw [e] at bs
          exact same_degree hh le (old.period _ e) bs eq
      · intro e
        rw [des]
        change s.descents ≤ H
        rw [equal]
        exact old.linear (deg.symm.trans e)
      · intro e
        exact False.elim (notnil (deg.symm.trans e))

/-- The leading coefficient of the upper bound is one, uniformly over
    labels with a given number of drops. -/
theorem sharp_period (n : Nat) (a : Label) (ha : Valid n a)
    (pos : 0 < (census n a).cycles) :
    n * turnPeriod n (census n a) ≤ (n + a.length) * n ^ degree a := by
  have bounds := estimate n a ha pos
  refine Nat.le_trans (Nat.mul_le_mul_left n (Nat.div_le_self _ _)) ?_
  cases e : degree a with
  | zero =>
    rw [bounds.empty e]
    simp [census]
  | succ k =>
    rw [Nat.pow_succ, Nat.mul_comm n, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (bounds.period _ e)

private theorem length_le_cost (n : Nat) (a : Label) (ha : Valid n a) :
    a.length ≤ (columns a).sum := by
  induction a generalizing n with
  | nil => exact Nat.le_refl 0
  | cons p a ih =>
    obtain ⟨H,d⟩ := p
    obtain ⟨high,_,_,_,tail⟩ := ha
    have := ih _ tail
    change a.length+1 ≤ H + (columns a).sum
    omega

theorem sharp_upper (n b k T : Nat) (hn : 0 < n) (large : 2*b ≤ n)
    (cap : 2*b < (k+1)*(k+2)) {w : List Bool} (hw : w ∈ Examples.starts n b)
    (ht : Exact b T w) : n*T ≤ (n+b)*n^k := by
  have blocked : w ∈ blockedStarts n b := by
    apply List.mem_filter.mpr
    refine ⟨hw,?_⟩
    cases h : hasBlock b w with
    | true => rfl
    | false =>
      have e : w ∈ unblockedStarts n b := List.mem_filter.mpr ⟨hw,by simp [h]⟩
      rw [no_unblocked n b hn large] at e
      contradiction
  obtain ⟨a,valid,sum,f⟩ := blocked_label n b hn w blocked
  obtain ⟨rs,_,len,_,cover,_⟩ := visit_multiplicity n a valid
  obtain ⟨r,hr,_⟩ := cover _ f
  have pos : 0 < (census n a).cycles := len ▸ List.length_pos_of_mem hr
  have cost := length_le_cost n a valid
  have tri := degree_bound n a valid
  rw [sum] at cost tri
  have deg : degree a ≤ k := by
    by_cases h : degree a ≤ k
    · exact h
    · have le : (k+1)*(k+2) ≤ degree a * (degree a+1) := Nat.mul_le_mul (by omega) (by omega)
      omega
  have ha := (mem_labels n b a).mpr ⟨valid,sum⟩
  rw [exact_unique ht (family_word ha f).2]
  exact Nat.le_trans (sharp_period _ _ valid pos)
    (Nat.mul_le_mul (Nat.add_le_add_left cost n) (Nat.pow_le_pow_right hn deg))

end PrimeGeometry.Layers
