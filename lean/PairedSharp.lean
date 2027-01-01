import PairedOffsets

/-!
# Five samples are necessary for separated pairs

Each rival agrees outside one of five disjoint intervals. Thus any
set of raw offset samples identifying this target must hit all five.
-/

namespace PrimeGeometry.Squares.PairedSharp

def Identifies (k a b d e : Nat) (xs : List Nat) : Prop :=
  (∀ i ∈ xs, i ≤ k) ∧
  ∀ h v : List Nat, h.sum+v.sum = a+b+d+e →
    (∀ x ∈ h, 0 < x) → (∀ x ∈ v, 0 < x) →
    (∀ i ∈ xs, offset k h v i = offset k [a,b] [d,e] i) →
    (h = [a,b] ∨ h = [b,a]) ∧ (v = [d,e] ∨ v = [e,d])

theorem sufficient {k a b d e : Nat}
    (ha : 0 < a) (ab : a ≤ b) (he : 0 < e) (ed : e ≤ d) (fit : a+b+d+e ≤ k) :
    Identifies k a b d e [a-1,a,b,PairedOffsets.probe k d e,k-1] := by
  constructor
  · intro i mem
    simp [PairedOffsets.probe] at mem
    split at mem <;> omega
  · intro h v cost ph pv agree
    exact PairedOffsets.samples ha ab he ed rfl cost fit ph pv agree

private theorem hit {k a b d e : Nat} {xs : List Nat}
    (fit : a+b+d+e ≤ k) (id : Identifies k a b d e xs)
    (P : Nat → Prop) (h v : List Nat) (cost : h.sum+v.sum = a+b+d+e)
    (ph : ∀ x ∈ h, 0 < x) (pv : ∀ x ∈ v, 0 < x)
    (diff : ¬ ((h = [a,b] ∨ h = [b,a]) ∧ (v = [d,e] ∨ v = [e,d])))
    (same : ∀ i, i ≤ k → ¬ P i →
       upper i h + 2*v.sum + lower k i [d,e] =
       upper i [a,b] + 2*[d,e].sum + lower k i v) :
    ∃ i ∈ xs, P i := by
  apply Classical.byContradiction
  intro miss
  apply diff
  apply id.2 h v cost ph pv
  intro i mem
  have hi := id.1 i mem
  have one := offset_identity (k := k) (h := h) (v := v) (by omega) hi
  have two := offset_identity (k := k) (h := [a,b]) (v := [d,e]) (by simp; omega) hi
  have := same i hi (fun hp => miss ⟨i,mem,hp⟩)
  omega

theorem necessary {k a b d e : Nat} {xs : List Nat}
    (ha : 2 ≤ a) (ab : a+2 ≤ b) (he : 2 ≤ e) (ed : e+2 ≤ d)
    (fit : a+b+d+e ≤ k) (id : Identifies k a b d e xs) :
    5 ≤ xs.length := by
  -- Split the smaller raise into two.
  obtain ⟨p,mp,hp⟩ := hit fit id (fun i => i < a) [1,a-1,b] [d,e]
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp)
    (by
      intro i _ h
      simp [upper, h, show ¬ i < 1 by omega, show ¬ i < a-1 by omega])
  -- Transfer one unit from the larger raise to the smaller.
  obtain ⟨q,mq,hq⟩ := hit fit id (fun i => a ≤ i ∧ i < b) [a+1,b-1] [d,e]
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    (by
      intro i _ h
      by_cases lt : i < a
      · simp only [upper, ite_eq_left lt, ite_eq_left (show i < a+1 by omega),
            ite_eq_left (show i < b by omega), ite_eq_left (show i < b-1 by omega)]
        omega
      · simp [upper, lt, show ¬ i < a+1 by omega, show ¬ i < b by omega,
            show ¬ i < b-1 by omega])
  -- Transfer one unit from the larger repeat to the larger raise.
  obtain ⟨u,mu,hu⟩ := hit fit id (fun i => b ≤ i ∧ i ≤ k-d) [a,b+1] [d-1,e]
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    (by
      intro i _ h
      simp only [upper, lower, List.sum_cons, List.sum_nil]
      by_cases lt : i < b
      · rw [ite_eq_left lt, ite_eq_left (show i < b+1 by omega)]
        omega
      · rw [ite_eq_right lt, ite_eq_right (show ¬ i < b+1 by omega)]
        omega)
  -- Transfer one unit from the larger repeat to the smaller.
  obtain ⟨w,mw,hw⟩ := hit fit id (fun i => k-d < i ∧ i < k-e) [a,b] [d-1,e+1]
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    (by intro i _ h; simp only [lower, List.sum_cons, List.sum_nil]; omega)
  -- Split the smaller repeat into two.
  obtain ⟨z,mz,hz⟩ := hit fit id (fun i => k-e < i ∧ i < k) [a,b] [d,e-1,1]
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp)
    (by intro i hi h; simp only [lower, List.sum_cons, List.sum_nil]; omega)
  have nd : [p,q,u,w,z].Nodup := by simp; omega
  have sub : [p,q,u,w,z] ⊆ xs := by simp [List.cons_subset, mp, mq, mu, mw, mz]
  exact nd.length_le_of_subset sub

end PrimeGeometry.Squares.PairedSharp
