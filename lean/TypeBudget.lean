import ThreeTypes

/-!
# The least surplus needed for t cost types

The two lists count distinct entries separately. This arithmetic result
does not depend on any assumption about which candidates can win.
-/

namespace PrimeGeometry.Squares.TypeBudget

open ThreeTypes (types)

private theorem support (l : List Nat) :
    l.eraseDups.Nodup ∧ l.eraseDups.Sublist l := by
  match l with
  | [] => simp
  | a :: xs =>
    let ys := xs.filter fun b => !(b == a)
    have dec : ys.length < (a :: xs).length :=
      Nat.lt_succ_of_le (List.length_filter_le _ xs)
    obtain ⟨nd,sub⟩ := support ys
    rw [List.eraseDups_cons]
    exact ⟨List.nodup_cons.mpr ⟨by simp,nd⟩,
      (sub.trans List.filter_sublist).cons_cons a⟩
termination_by l.length

private theorem sub_sum {l r : List Nat} (sub : l.Sublist r) : l.sum ≤ r.sum := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [List.sum_cons]; omega
  | cons_cons _ _ ih => rw [List.sum_cons,List.sum_cons]; omega

private theorem distinct_cost (n : Nat) (l : List Nat)
    (pos : ∀ a ∈ l, 0 < a) (nd : l.Nodup) (len : l.length = n) :
    n*(n+1) ≤ 2*l.sum := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    have big : ∃ a ∈ l, n+1 ≤ a := by
      apply Classical.byContradiction
      intro no
      have sub : l ⊆ List.range' 1 n := by
        intro a mem
        have lo := pos a mem
        have hi : ¬ n+1 ≤ a := fun h => no ⟨a,mem,h⟩
        exact List.mem_range'_1.mpr ⟨lo, by omega⟩
      have := nd.length_le_of_subset sub
      rw [List.length_range'] at this
      omega
    obtain ⟨a,mem,ge⟩ := big
    have bound := ih (l.erase a) (fun b hb => pos b (List.erase_subset hb)) (nd.erase a)
      (by rw [List.length_erase_of_mem mem,len]; omega)
    rw [(List.perm_cons_erase mem).sum_nat, List.sum_cons]
    rw [show (n+1)*(n+1+1) = n*(n+1)+2*(n+1) by grind]
    omega

theorem one_list (l : List Nat) (pos : ∀ a ∈ l, 0 < a) :
    l.eraseDups.length*(l.eraseDups.length+1) ≤ 2*l.sum := by
  obtain ⟨nd,sub⟩ := support l
  exact Nat.le_trans (distinct_cost _ _ (fun a mem => pos a (sub.subset mem)) nd rfl)
    (Nat.mul_le_mul_left _ (sub_sum sub))

def price (t : Nat) := (t+1)*(t+1)/4

private theorem balance (a b : Nat) :
    (a+b+1)*(a+b+1) ≤ 2*(a*(a+1)+b*(b+1))+1 := by
  have ord (u v : Nat) (h : u ≤ v) :
      (u+v+1)*(u+v+1) ≤ 2*(u*(u+1)+v*(v+1))+1 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have eq : d*d+(u+(u+d)+1)*(u+(u+d)+1) = 2*(u*(u+1)+(u+d)*(u+d+1))+1 := by grind
    omega
  rcases Nat.le_total a b with ab|ba
  · exact ord a b ab
  rw [Nat.add_comm a b,Nat.add_comm (a*(a+1)) (b*(b+1))]
  exact ord b a ba

theorem lower {h v : List Nat} (ph : ∀ a ∈ h, 0 < a) (pv : ∀ d ∈ v, 0 < d) :
    price (types h v) ≤ h.sum + v.sum := by
  have hh := one_list h ph
  have vv := one_list v pv
  have := balance h.eraseDups.length v.eraseDups.length
  unfold price types
  omega

private theorem interval_sum (n : Nat) : 2*(List.range' 1 n).sum = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_1_concat, List.sum_append, List.sum_cons, List.sum_nil]
    grind

private theorem same_length (l r : List Nat) (nd : r.Nodup) (same : ∀ x, x ∈ l ↔ x ∈ r) :
    l.eraseDups.length = r.length := by
  apply Nat.le_antisymm
  · apply (support l).1.length_le_of_subset
    intro a mem
    exact (same a).mp (List.mem_eraseDups.mp mem)
  · apply nd.length_le_of_subset
    intro a mem
    exact List.mem_eraseDups.mpr ((same a).mpr mem)

/-- Exactly t positive types can be bought with surplus r precisely
    when the two initial segments fit. The longer one takes all padding. -/
theorem attainable (t r : Nat) (pos : 0 < t) :
    (∃ h v : List Nat, (∀ a ∈ h, 0 < a) ∧ (∀ d ∈ v, 0 < d) ∧
      h.sum+v.sum = r ∧ types h v = t) ↔ price t ≤ r := by
  constructor
  · rintro ⟨h,v,ph,pv,rfl,rfl⟩
    exact lower ph pv
  intro fit
  let b := t/2
  let a := t-b
  have shape : a = b ∨ a = b+1 := by unfold a b; omega
  have ab : a+b = t := by unfold a b; omega
  have start : 1 ≤ a := by omega
  let h := List.range' 1 a
  let v := List.range' 1 b
  have cost : h.sum+v.sum = price t := by
    have ha : 2*h.sum = a*(a+1) := interval_sum _
    have hb : 2*v.sum = b*(b+1) := interval_sum _
    have val : (t+1)*(t+1) = 2*(a*(a+1)+b*(b+1))+1 ∨
        (t+1)*(t+1) = 2*(a*(a+1)+b*(b+1)) := by
      rcases shape with e|e
      · left; rw [← ab,e]; grind
      · right; rw [← ab,e]; grind
    unfold price
    omega
  let spare := r-price t
  have ones (n : Nat) : (List.replicate n 1).sum = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.sum_cons,ih]; omega
  have same (x : Nat) : x ∈ h ++ List.replicate spare 1 ↔ x ∈ h := by
    rw [List.mem_append,List.mem_replicate]
    exact ⟨fun m => m.elim id (fun e => List.mem_range'_1.mpr (by omega)),Or.inl⟩
  refine ⟨h ++ List.replicate spare 1,v,?_,?_,?_,?_⟩
  · intro x hx
    exact (List.mem_range'_1.mp ((same x).mp hx)).1
  · intro x hx
    exact (List.mem_range'_1.mp hx).1
  · rw [List.sum_append,ones]; unfold spare; omega
  · unfold types
    rw [same_length _ h (List.nodup_range' 1) same,
        same_length v v (List.nodup_range' 1) (fun _ => Iff.rfl)]
    simpa [h,v] using ab

/-- Square test for the largest affordable number of types. -/
theorem fits (t r : Nat) : price t ≤ r ↔ (t+1)*(t+1) ≤ 4*r+3 := by
  unfold price
  omega

/-- If every list can strictly beat all lists with fewer types at some
    width, then no cap smaller than the largest affordable count can
    preserve the minimum. The strict comparisons are a hypothesis. -/
theorem necessary {r cap : Nat} (value : Nat → List Nat → List Nat → Nat)
    (expose : ∀ h v : List Nat, (∀ a ∈ h, 0 < a) → (∀ d ∈ v, 0 < d) →
      h.sum+v.sum = r → ∃ n, ∀ a b : List Nat,
        (∀ x ∈ a, 0 < x) → (∀ x ∈ b, 0 < x) → a.sum+b.sum = r →
        types a b < types h v → value n h v < value n a b)
    (keep : ∀ n, ∀ h v : List Nat, (∀ a ∈ h, 0 < a) → (∀ d ∈ v, 0 < d) →
      h.sum+v.sum = r → ∃ a b : List Nat, (∀ x ∈ a, 0 < x) ∧ (∀ x ∈ b, 0 < x) ∧
        a.sum+b.sum = r ∧ types a b ≤ cap ∧ value n a b ≤ value n h v) :
    4*r+3 < (cap+2)*(cap+2) := by
  apply Nat.lt_of_not_ge
  intro ge
  obtain ⟨h,v,ph,pv,total,count⟩ := (attainable (cap+1) r (by omega)).mpr
    ((fits (cap+1) r).mpr ge)
  obtain ⟨n,strict⟩ := expose h v ph pv total
  obtain ⟨a,b,pa,pb,sum,few,win⟩ := keep n h v ph pv total
  exact Nat.not_lt_of_ge win (strict a b pa pb sum (by omega))

end PrimeGeometry.Squares.TypeBudget
