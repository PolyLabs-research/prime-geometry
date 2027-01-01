import ReadingSplit
import ReadingPlateau
import ReadingTransport
import ReadingExtension
import ReadingReverse

/-!
# A minimum can change at most once

A certificate either has room for a separate reading between the two
ends, or every late reading has to do a specific job. In the latter case
we can move the certificate to a smaller height. Only a unit raise
paired with a single repeat ever gets cheaper.
-/

namespace PrimeGeometry.Squares.ReadingMotion
open ReadingChange ReadingSharp ReadingWindows Readings

variable {k l j m n t : Nat} {H V P Q xs : List Nat}

/-- No larger repeat total can imitate a tight certificate at height k
    if that certificate identifies the target at height l. -/
def Transfer (k l : Nat) (H V : List Nat) : Prop :=
  ∀ (P Q : List Nat) (d : Nat), Late V Q →
    (∀ i ∈ P, ∃ a ∈ H, i < a) → (∀ d' ∈ V, d' ≤ d) → d ≤ V.sum →
    (d = 0 ∨ (d ∈ V ∧ (2 ≤ V.count d ∨ (3 ≤ d ∧ 2*d ≤ V.sum+1 ∧ Twins V (d-1))))) →
    d ∈ Q → (∀ c ∈ Q, c ≤ d) → Identifies l H V (tests l P Q) →
    ∀ h v : List Nat, h.sum+v.sum = H.sum+V.sum → Pos h → Pos v →
      (∀ i ∈ tests k P Q, offset k h v i = offset k H V i) → v.sum ≤ V.sum

theorem down (fit : H.sum + V.sum ≤ k) (kl : k ≤ l)
    (ph : Pos H) (pv : Pos V) : Transfer k l H V :=
  fun _ _ _ _ active cap dT _ incl lim id _ _ =>
    ReadingExtension.bound ReadingTransport.strip fit kl ph pv active cap dT incl lim id

private theorem move_tests (fit : H.sum+V.sum ≤ k) (room : H.sum+V.sum ≤ l)
    (ph : Pos H) (pv : Pos V) (move : Transfer k l H V)
    (early : Early H P) (late : Late V Q) (small : Q.length ≤ (windows V).length)
    (active : ∀ i ∈ P, ∃ a ∈ H, i < a) (id : Identifies l H V (tests l P Q)) :
    Identifies k H V (tests k P Q) := by
  obtain ⟨d,top,dT,lim,incl,wide⟩ := ReadingSplit.last room ph pv late small active id
  have form := ReadingSplit.shape pv late small top incl
  have big : Identifies l H V (tests l P (d :: Q)) := by
    refine ⟨ReadingSplit.tests_valid room early, ?_⟩
    intro h v cost a b eq
    apply id.2 h v cost a b
    intro i mi
    apply eq
    rcases List.mem_append.mp mi with m | m
    · exact List.mem_append_left _ m
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ m)
  refine ⟨ReadingSplit.tests_valid fit early, ?_⟩
  intro h v cost a b eq
  have same := ReadingSplit.add_cap fit incl cost eq
  have lower := ReadingSplit.no_less fit top wide cost
    (same (k-d) (List.mem_append_right _ List.mem_cons_self))
  have more : Late V (d::Q) := by
    intro w win
    obtain ⟨c,m,i⟩ := late w win
    exact ⟨c,List.mem_cons_of_mem _ m,i⟩
  have high := move P (d :: Q) d more active top dT form List.mem_cons_self
    (List.forall_mem_cons.mpr ⟨Nat.le_refl _,lim⟩) big h v cost a b same
  exact ReadingSplit.recover fit pv early late cost a b (by omega) eq


/-- Whenever larger-repeat rivals can be carried forward, minimum
    certificates can be carried back with no increase in length. -/
theorem compare (fit : H.sum+V.sum ≤ k) (room : H.sum+V.sum ≤ l)
    (ph : Pos H) (pv : Pos V) (normal : ¬(H = [1] ∧ V.length = 1))
    (move : Transfer k l H V) (first : Minimum k H V m) (last : Minimum l H V n) :
    m ≤ n := by
  obtain ⟨xs,id,len⟩ := last.1
  obtain ⟨P,Q,early,late,size,cert⟩ := ReadingSplit.split room ph pv id
  have low := ReadingSplit.late_lower late
  by_cases spare : (windows V).length < Q.length
  · obtain ⟨ys,ok,bound⟩ := ReadingPlateau.extra fit ph pv early normal
    have := first.2 ys ok
    omega
  by_cases hit : ∃ i ∈ P, ∀ a ∈ H, a ≤ i
  · obtain ⟨ys,ok,bound⟩ := ReadingPlateau.included fit ph pv early hit
    have := first.2 ys ok
    omega
  have active : ∀ i ∈ P, ∃ a ∈ H, i < a := by
    intro i mi
    apply Classical.byContradiction
    intro no
    exact hit ⟨i,mi,fun a ma => Nat.le_of_not_gt (fun h => no ⟨a,ma,h⟩)⟩
  have ok := move_tests fit room ph pv move early late (by omega) active cert
  have := first.2 _ ok
  simp only [tests, List.length_append, List.length_map] at this
  omega

theorem within_one (fit : H.sum+V.sum ≤ k) (room : H.sum+V.sum ≤ l)
    (ph : Pos H) (pv : Pos V) (normal : ¬(H = [1] ∧ V.length = 1))
    (first : Minimum k H V m) (last : Minimum l H V n) : n ≤ m+1 := by
  obtain ⟨xs,id,len⟩ := first.1
  obtain ⟨P,Q,early,late,size,_⟩ := ReadingSplit.split fit ph pv id
  have := ReadingSplit.late_lower late
  obtain ⟨ys,ok,bound⟩ := ReadingPlateau.extra room ph pv early normal
  have := last.2 ys ok
  omega

theorem monotone (fit : H.sum+V.sum ≤ k) (kl : k ≤ l)
    (ph : Pos H) (pv : Pos V) (normal : ¬(H = [1] ∧ V.length = 1))
    (first : Minimum k H V m) (last : Minimum l H V n) : m ≤ n ∧ n ≤ m+1 :=
  ⟨compare fit (by omega) ph pv normal (down fit kl ph pv) first last,
    within_one fit (by omega) ph pv normal first last⟩


/-- The earlier constructive bound makes this a nonempty minimisation. -/
theorem exists_minimum (fit : H.sum + V.sum ≤ k) (ph : Pos H) (pv : Pos V) :
    ∃ m, Minimum k H V m := by
  obtain ⟨xs,id,_⟩ := Readings.sufficient fit ph pv
  suffices ∀ n, (∃ ys, Identifies k H V ys ∧ ys.length = n) → ∃ m, Minimum k H V m from
    this _ ⟨xs,id,rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ok
    by_cases all : ∀ ys, Identifies k H V ys → n ≤ ys.length
    · exact ⟨n,ok,all⟩
    · apply Classical.byContradiction
      intro none
      apply all
      intro ys cert
      exact Nat.le_of_not_gt (fun lt => none (ih _ lt ⟨ys,cert,rfl⟩))

theorem unique (a : Minimum k H V m) (b : Minimum k H V n) : m = n := by
  obtain ⟨xs,ok,len⟩ := a.1
  obtain ⟨ys,test,size⟩ := b.1
  have := a.2 ys test
  have := b.2 xs ok
  omega

/-- The one exceptional family. It drops exactly at the first spare row. -/
theorem exceptional {d : Nat} (hd : 0 < d) (fit : d+1 ≤ k) :
    Minimum k [1] [d] ((if d = 1 then 1 else 2) + (if k = d+1 then 1 else 0)) := by
  by_cases one : d = 1
  · subst d
    by_cases tight : k = 2
    · subst k
      exact ReadingStable.sharp.1
    · have same := (ReadingStable.minimum_iff_early (H := [1]) (V := [1]) (k := 3) (l := k)
        (by decide) (by simp; omega)).mp ReadingStable.sharp.2
      simpa [tight] using same
  · rw [ite_eq_right one]
    split
    · next eq => subst k; exact ReadingHeight.tight (by omega)
    · exact ReadingHeight.slack (by omega) (by omega)


/-- Even allowing arbitrary gaps between three heights, at least
    one of the two successive comparisons is an equality. -/
theorem no_oscillation (fit : H.sum+V.sum ≤ k) (kl : k ≤ l) (lj : l ≤ j)
    (ph : Pos H) (pv : Pos V)
    (first : Minimum k H V m) (middle : Minimum l H V n) (last : Minimum j H V t) :
    m = n ∨ n = t := by
  by_cases special : H = [1] ∧ V.length = 1
  · obtain ⟨rfl,len⟩ := special
    obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp len
    have hd := pv d (by simp)
    simp at fit
    have := unique first (exceptional hd (by omega))
    have := unique middle (exceptional hd (by omega))
    have := unique last (exceptional hd (by omega))
    repeat' first | omega | split at *
  · have := monotone fit kl ph pv special first middle
    have := monotone (by omega) lj ph pv special middle last
    have := within_one fit (by omega) ph pv special first last
    omega

end PrimeGeometry.Squares.ReadingMotion
