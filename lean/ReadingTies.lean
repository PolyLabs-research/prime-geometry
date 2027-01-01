import ReadingSharp
import PairedOffsets

/-!
# Four readings when all costs coincide

Take at least two raises and at least two repeats, each of the same
size a ≥ 2. Reading 0 and a identifies all the raises. Reading k-a
and k-1 then recovers all the repeats. Four are necessary even when
the rival may have a different number of each kind of cost.
-/

namespace PrimeGeometry.Squares.ReadingTies

open ReadingSharp

private theorem positive {a : Nat} (ha : 2 ≤ a) (n : Nat) :
    ∀ x ∈ List.replicate n a, 0 < x := by
  intro x hx
  have := (List.mem_replicate.mp hx).2
  omega

private theorem initial {k : Nat} {h v : List Nat}
    (fit : h.sum+v.sum ≤ k) (pos : ∀ x ∈ h, 0 < x) :
    offset k h v 0 + h.length = k^2 + 2*(h.sum+v.sum) := by
  have zero := (lower_zero k 0 v).mpr (fun _ m => by have := cost_le m; omega)
  have eq : upper 0 h + h.length = 2*h.sum := by
    clear fit
    induction h with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forall_mem_cons] at pos
      have := ih pos.2
      rw [upper,List.length_cons,List.sum_cons]
      split <;> omega
  have id := offset_identity fit (i := 0) (by omega)
  rw [zero] at id
  omega

private theorem quiet {k i : Nat} {v : List Nat}
    (zero : copies k i v = 0) : lower k i v = 0 := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    rw [copies] at zero
    split at zero
    · omega
    · rw [lower,ih (by omega)]
      omega

private theorem bound {a : Nat} (ha : 2 ≤ a) (h : List Nat) :
    2*h.sum ≤ upper a h + 2*(h.length*a) ∧
    (2*h.sum = upper a h + 2*(h.length*a) → h = List.replicate h.length a) := by
  induction h with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,List.sum_cons,upper,Nat.succ_mul xs.length a]
    constructor
    · split <;> omega
    · intro eq
      have e : x = a := by split at eq <;> omega
      have t := ih.2 (by split at eq <;> omega)
      exact (List.cons.injEq _ _ _ _).mpr ⟨e,t⟩

private theorem uniform {a : Nat} {v : List Nat} (small : ∀ x ∈ v, x ≤ a) :
    v.sum ≤ v.length*a ∧ (v.sum = v.length*a → v = List.replicate v.length a) := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at small
    have h := ih small.2
    rw [List.length_cons,List.replicate_succ,List.sum_cons,Nat.succ_mul xs.length a]
    simp only [List.cons.injEq]
    exact ⟨by omega, fun _ => ⟨by omega,h.2 (by omega)⟩⟩

/-- The first two readings force the number and size of the raises.
    The last two force the number and size of the repeats. -/
theorem sufficient {k a h v : Nat} (ha : 2 ≤ a) (hh : 2 ≤ h) (hv : 2 ≤ v)
    (fit : (List.replicate h a).sum + (List.replicate v a).sum ≤ k) :
    Identifies k (List.replicate h a) (List.replicate v a) [0,a,k-a,k-1] := by
  let H := List.replicate h a
  let V := List.replicate v a
  change H.sum + V.sum ≤ k at fit
  have up : 2*a ≤ H.sum := by
    unfold H
    rw [List.sum_replicate_nat]
    exact Nat.mul_le_mul_right a hh
  have down : 2*a ≤ V.sum := by
    unfold V
    rw [List.sum_replicate_nat]
    exact Nat.mul_le_mul_right a hv
  refine ⟨by simp; omega, ?_⟩
  intro l w cost pl pw agree
  change l.sum + w.sum = H.sum + V.sum at cost
  change ∀ i ∈ [0,a,k-a,k-1], offset k l w i = offset k H V i at agree
  have budget : l.sum + w.sum ≤ k := by omega
  have len : l.length = h := by
    have t := initial fit (positive ha h)
    have r := initial budget pl
    rw [agree 0 (by simp)] at r
    have : H.length = h := List.length_replicate
    omega
  have point : offset k l w a + a^2 = k^2 + 2*V.sum := by
    rw [agree a (by simp)]
    have t := offset_identity fit (i := a) (by omega)
    have az := (upper_zero a H).mpr (fun x m => Nat.le_of_eq (List.mem_replicate.mp m).2)
    have vz := (lower_zero k a V).mpr (fun x m => by have := cost_le m; omega)
    rw [az,vz] at t
    omega
  have zero := PairedOffsets.no_shift budget (by omega : a + V.sum < k) point
  have raised : l = H := by
    have calc1 := offset_identity budget (i := a) (by omega)
    rw [quiet zero] at calc1
    have sz : H.sum = h*a := List.sum_replicate_nat
    have ident := (bound ha l).2 (by rw [len]; omega)
    rw [len] at ident
    exact ident
  subst l
  have total : w.sum = V.sum := by omega
  have count : w.length = v := by
    have target := PairedOffsets.count_repeats fit (by omega) (positive ha v)
    have rival := PairedOffsets.count_repeats budget (by omega) pw
    rw [agree _ (by simp)] at rival
    have : V.length = v := List.length_replicate
    omega
  have small : ∀ x ∈ w, x ≤ a := by
    have r := offset_identity budget (i := k-a) (by omega)
    have t := offset_identity fit (i := k-a) (by omega)
    rw [agree _ (by simp)] at r
    have vz := (lower_zero k (k-a) V).mpr (fun x m => by
      have := (List.mem_replicate.mp m).2
      omega)
    have eq : lower k (k-a) w = 0 := by omega
    intro x hx
    have := (lower_zero _ _ _).mp eq x hx
    omega
  have repeated := (uniform small).2 (by rw [count,total]; exact List.sum_replicate_nat)
  rw [count] at repeated
  exact ⟨.refl _,List.Perm.of_eq repeated⟩


/-- At least one reading must occur within the region of difference
    of any rival with the same total cost. -/
private theorem hit {k : Nat} {H V xs : List Nat}
    (fit : H.sum + V.sum ≤ k) (id : Identifies k H V xs)
    (P : Nat → Prop) (h v : List Nat) (cost : h.sum + v.sum = H.sum + V.sum)
    (ph : ∀ x ∈ h, 0 < x) (pv : ∀ x ∈ v, 0 < x)
    (diff : ¬ (h.Perm H ∧ v.Perm V))
    (same : ∀ i, i ≤ k → ¬ P i →
       upper i h + 2*v.sum + lower k i V =
       upper i H + 2*V.sum + lower k i v) :
    ∃ i ∈ xs, P i := by
  apply Classical.byContradiction
  intro miss
  apply diff
  apply id.2 h v cost ph pv
  intro i mem
  have hi := id.1 i mem
  have one := offset_identity (k := k) (h := h) (v := v) (by omega) hi
  have two := offset_identity fit hi
  have := same i hi (fun hp => miss ⟨i,mem,hp⟩)
  omega

private theorem double {k a : Nat} {h v xs : List Nat}
    (ha : 2 ≤ a) (ph : ∀ x ∈ h, 0 < x) (pv : ∀ x ∈ v, 0 < x)
    (fit : (a::a::h).sum + (a::a::v).sum ≤ k)
    (id : Identifies k (a::a::h) (a::a::v) xs) :
    4 ≤ xs.length := by
  have haH : ∀ x ∈ a::h, 0 < x := List.forall_mem_cons.mpr ⟨by omega, ph⟩
  have haV : ∀ x ∈ a::v, 0 < x := List.forall_mem_cons.mpr ⟨by omega, pv⟩
  have hn : ∀ x ∈ a::a::h, 0 < x := List.forall_mem_cons.mpr ⟨by omega, haH⟩
  have vn : ∀ x ∈ a::a::v, 0 < x := List.forall_mem_cons.mpr ⟨by omega, haV⟩
  have room : 4*a ≤ k := by simp only [List.sum_cons] at fit; omega
  -- The two repeat rivals force a reading after k-a and another at k-a.
  obtain ⟨z, mz, _, hz⟩ := first_repeat ha hn haV fit id
  obtain ⟨y,my,hy⟩ := hit fit id (fun i => i = k-a) (a::a::h) ((a-1)::(a+1)::v)
    (by simp only [List.sum_cons]; omega) hn
    (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, pv⟩)
    (by
      intro same
      have eq := same.2.count_eq a
      simp [show a-1 ≠ a by omega] at eq <;> omega)
    (by intro i hi miss; simp only [List.sum_cons, lower]; omega)
  obtain ⟨p,mp,hp⟩ := first_raise ha haH vn fit id
  have another : ∃ q ∈ xs, q ≠ p ∧ q < k-a := by
    by_cases endpt : p = a-1
    · -- At a-1 the unit raise has already ended. Replacing two raises
      -- with it frees 2a-1 units to add to the first repeat.
      subst p
      apply hit fit id (fun i => i ≠ a-1 ∧ i < k-a) (1::h) ((3*a-1)::a::v)
      · simp only [List.sum_cons]; omega
      · exact List.forall_mem_cons.mpr ⟨by decide, ph⟩
      · exact List.forall_mem_cons.mpr ⟨by omega, haV⟩
      · intro same
        have := same.1.length_eq
        simp at this
      · intro i hi miss
        simp only [upper, lower, List.sum_cons]
        split <;> split <;> omega
    · -- The first reading was earlier, so moving one unit between
      -- two tied raises forces a second one at a-1 or a.
      obtain ⟨q,mq,hq⟩ := hit fit id (fun i => i = a-1 ∨ i = a)
        ((a-1)::(a+1)::h) (a::a::v)
        (by simp only [List.sum_cons]; omega)
        (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, ph⟩) vn
        (by
          intro same
          have eq := same.1.count_eq a
          simp [show a-1 ≠ a by omega] at eq <;> omega)
        (by
          intro i hi miss
          simp only [upper]
          split <;> split <;> split <;> omega)
      exact ⟨q,mq,by omega,by omega⟩
  obtain ⟨q,mq,hqp,hq⟩ := another
  have nd : [p,q,y,z].Nodup := by simp; omega
  have subset : [p,q,y,z] ⊆ xs := by simp [List.cons_subset,mp,mq,my,mz]
  exact nd.length_le_of_subset subset

/-- Four readings are necessary for tied lists of any lengths at least two. -/
theorem necessary {k a h v : Nat} {xs : List Nat}
    (ha : 2 ≤ a) (hh : 2 ≤ h) (hv : 2 ≤ v)
    (fit : (List.replicate h a).sum + (List.replicate v a).sum ≤ k)
    (id : Identifies k (List.replicate h a) (List.replicate v a) xs) :
    4 ≤ xs.length := by
  rw [show h = h-2+1+1 by omega, show v = v-2+1+1 by omega] at fit id
  simp only [List.replicate_succ] at fit id
  exact double ha (positive ha _) (positive ha _) fit id

end PrimeGeometry.Squares.ReadingTies
