import ReadingDeadline
import ReadingLocation

/-!
# The complete profile as the height varies

Apart from one unit raise with one repeat, the reading minimum has
only one possible upward step. Its location is determined by the two
largest costs. Two minimum evaluations suffice to settle all heights.
-/

namespace PrimeGeometry.Squares.ReadingProfile

open ReadingChange ReadingMotion Readings ReadingWindows

variable {k l b d m n t : Nat} {H V : List Nat}

/-- A rise needs exactly two largest raises, and the two largest
    repeats must form an isolated consecutive pair of singletons. -/
def Crosses (H V : List Nat) (k l : Nat) : Prop :=
  ∃ b d, Top b H ∧ Top d V ∧ H.count b = 2 ∧ Twins V (d-1) ∧
    k+2 < 3*b+d ∧ 3*b+d ≤ l+2

private theorem no_repeats (fit : H.sum+[].sum ≤ k) (room : H.sum+[].sum ≤ l)
    (ph : Pos H) : Transfer k l H [] := by
  intro P Q d _ active _ dT _ _ limit id h v cost ah _ matchAll
  apply Nat.le_of_not_gt
  intro more
  obtain ⟨t,pt,_,save,same⟩ :=
    ReadingExtension.strip_early ReadingTransport.strip fit ph active cost ah more
      (fun i m => matchAll i (List.mem_append_left _ m))
  let w := List.replicate (H.sum-t.sum) 1
  have pw : Pos w := by
    intro x mx
    have e := (List.mem_replicate.mp mx).2
    omega
  have budget : t.sum+w.sum = H.sum+[].sum := by
    simp [w,List.sum_replicate_nat]; omega
  have last : ∀ i ∈ P, i ≤ H.sum-1 := by
    intro i m
    obtain ⟨a,ma,lt⟩ := active i m
    have := cost_le ma
    omega
  have late : ∀ c ∈ Q, c ≤ ([] : List Nat).sum :=
    fun c mc => Nat.le_trans (limit c mc) dT
  have ok := ReadingExtension.match_tests room (by omega) last late budget
    (by omega) same (by intro x mx; have := (List.mem_replicate.mp mx).2; omega)
    (by
      intro c m
      have e : c = 0 := Nat.eq_zero_of_le_zero (late c m)
      simp [e,capped,w,List.sum_replicate_nat])
  have := (id.2 t w budget pt pw ok).1.sum_nat
  omega

/-- If the number of readings increases, both the shape and the
    exact location of the increase are forced. -/
theorem rise (fit : H.sum+V.sum ≤ k) (kl : k ≤ l)
    (ph : Pos H) (pv : Pos V) (normal : ¬(H = [1] ∧ V.length = 1))
    (first : Minimum k H V m) (last : Minimum l H V n) (up : m < n) :
    n = m+1 ∧ Crosses H V k l := by
  have := monotone fit kl ph pv normal first last
  refine ⟨by omega, ?_⟩
  apply Classical.byContradiction
  intro no
  apply Nat.not_le.mpr up
  refine ReadingMotion.compare (by omega) fit ph pv normal ?_ last first
  by_cases empty : V = []
  · subst V
    exact no_repeats (by omega) fit ph
  by_cases none : H = []
  · intro P Q d _ _ _ _ _ _ _ _ h v cost _ _ _
    simp [none] at cost
    omega
  let b := H.max none
  let d := V.max empty
  have top : Top b H := ⟨List.max_mem none,fun _ m => List.le_max_of_mem m⟩
  have vt : Top d V := ⟨List.max_mem empty,fun _ m => List.le_max_of_mem m⟩
  apply ReadingLocation.transfer (by omega) fit ph pv top vt
  intro twice tw low
  exact Nat.le_of_not_gt (fun high => no ⟨b,d,top,vt,twice,tw,high,low⟩)


/-- Exhaustive alternatives for any two heights with the same target. -/
theorem changes (fit : H.sum+V.sum ≤ k) (kl : k ≤ l)
    (ph : Pos H) (pv : Pos V)
    (first : Minimum k H V m) (last : Minimum l H V n) :
    m = n ∨ (n = m+1 ∧ Crosses H V k l) ∨
      (m = n+1 ∧ H = [1] ∧ V.length = 1 ∧ k = H.sum+V.sum ∧ k < l) := by
  by_cases special : H = [1] ∧ V.length = 1
  · obtain ⟨rfl,len⟩ := special
    obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp len
    have hd := pv d (by simp)
    simp only [List.sum_cons,List.sum_nil] at fit ⊢
    have := ReadingMotion.unique first (exceptional hd (by omega))
    have := ReadingMotion.unique last (exceptional hd (by omega))
    by_cases eq : m = n
    · exact .inl eq
    · right; right
      simp only [List.length_cons,List.length_nil,true_and]
      repeat' first | omega | split at *
  · have h := monotone fit kl ph pv special first last
    by_cases eq : m = n
    · exact .inl eq
    · exact .inr (.inl (rise fit kl ph pv special first last (by omega)))

/-- If both maxima are present, computing at the budget and at the
    proposed step determines all heights, including when there is no rise. -/
theorem two_evaluations (ph : Pos H) (pv : Pos V) (top : Top b H) (vt : Top d V)
    (normal : ¬(H = [1] ∧ V.length = 1))
    (fit : H.sum+V.sum ≤ k) (threshold : H.sum+V.sum ≤ 3*b+d-2)
    (base : Minimum (H.sum+V.sum) H V m) (step : Minimum (3*b+d-2) H V n) :
    Minimum k H V (if k+2 < 3*b+d then m else n) := by
  obtain ⟨u,cert⟩ := exists_minimum fit ph pv
  have same (i j : Nat) (a : H.sum+V.sum ≤ i) (b' : H.sum+V.sum ≤ j)
      (e : 3*b+d ≤ i+2 → 3*b+d ≤ j+2) {x y : Nat}
      (left : Minimum i H V x) (right : Minimum j H V y) : x ≤ y :=
    ReadingMotion.compare a b' ph pv normal
      (ReadingLocation.transfer a b' ph pv top vt (fun _ _ => e)) left right
  split
  · have lo := (monotone (Nat.le_refl _) fit ph pv normal base cert).1
    have hi := same _ _ fit (Nat.le_refl _) (by omega) cert base
    exact (Nat.le_antisymm hi lo) ▸ cert
  · have lo := (monotone threshold (by omega) ph pv normal step cert).1
    have hi := same _ _ fit threshold (by omega) cert step
    exact (Nat.le_antisymm hi lo) ▸ cert

end PrimeGeometry.Squares.ReadingProfile
