import Std

/-!
# Why one column with a single upper choice forces the next one

Rows are turns read cyclically. The clock hypotheses hold for a cyclic
permutation of at least three rows. The argument only needs these local
properties, so the number of rows is arbitrary.

A column records the bit before the same pair is visited in each row.
The next time we see that pair is in the next row. Supply is measured
immediately before a visit, and the outgoing supply belongs to the next
column in the same row.
-/

namespace PrimeGeometry

structure Clock (R : Type) where
  next : R → R
  inj : Function.Injective next
  onto : Function.Surjective next
  long : ∀ t, next (next t) ≠ t

variable {R : Type} (c : Clock R)

def Legal (x : R → Bool) (f : R → Nat) : Prop :=
  ∀ t, x (c.next t) = true ↔ x t = false ∧ 0 < f t

def Transfer (x : R → Bool) (f g : R → Nat) : Prop :=
  ∀ t, g t + (x (c.next t)).toNat = f t + (x t).toNat

def Single (x : R → Bool) (r : R) : Prop :=
  ∀ t, x t = true ↔ t = r

/-- The source p is positive, and the only other possible supply is at its successor. -/
def Edge (f : R → Nat) (p : R) : Prop :=
  0 < f p ∧ ∀ t, t ≠ p → t ≠ c.next p → f t = 0

theorem next_ne (t : R) : c.next t ≠ t := by
  intro e
  exact c.long t (by rw [e, e])

variable {x : R → Bool} {f g : R → Nat} {p : R}

/-- The free counts identify the unique upper bit, in either direction. -/
theorem single_iff_edge (hx : Legal c x f) :
    Single x (c.next p) ↔ Edge c f p := by
  constructor
  · intro hs
    refine ⟨((hx p).mp ((hs _).mpr rfl)).2, ?_⟩
    intro t htp htn
    have ht : x t = false := Bool.eq_false_iff.mpr (fun h => htn ((hs t).mp h))
    apply Classical.byContradiction
    intro h
    exact htp (c.inj ((hs _).mp ((hx t).mpr ⟨ht, Nat.pos_of_ne_zero h⟩)))
  · rintro ⟨hp, hz⟩
    have xp : x p = false := by
      obtain ⟨s, he⟩ := c.onto p
      have hsp : s ≠ p := fun h => next_ne c p (h ▸ he : c.next p = p)
      have hsn : s ≠ c.next p := fun h => c.long p (by rw [← h, he])
      rw [← he, Bool.eq_false_iff]
      intro h
      have pos := ((hx s).mp h).2
      rw [hz s hsp hsn] at pos
      exact Nat.lt_irrefl _ pos
    have xn := (hx p).mpr ⟨xp, hp⟩
    intro t
    constructor
    · obtain ⟨s, rfl⟩ := c.onto t
      intro h
      obtain ⟨xs, fs⟩ := (hx s).mp h
      by_cases sp : s = p
      · exact congrArg c.next sp
      have sn : s ≠ c.next p := by
        intro e
        rw [e, xn] at xs
        contradiction
      exact False.elim ((Nat.ne_of_gt fs) (hz s sp sn))
    · rintro rfl
      exact xn

/-- One unit moves from p to the next row. If that empties p, turn the corner. -/
theorem step (hx : Legal c x f) (hs : Single x (c.next p)) (move : Transfer c x f g) :
    g p + 1 = f p ∧ g (c.next p) = f (c.next p) + 1 ∧
    (if g p = 0 then Edge c g (c.next p) else Edge c g p) := by
  have edge := (single_iff_edge c hx).mp hs
  have xp : x p = false := Bool.eq_false_iff.mpr (fun h => next_ne c p ((hs p).mp h).symm)
  have xn := (hs (c.next p)).mpr rfl
  have xnn : x (c.next (c.next p)) = false :=
    Bool.eq_false_iff.mpr (fun h => next_ne c _ ((hs _).mp h))
  have take : g p + 1 = f p := by simpa [xp, xn] using move p
  have give : g (c.next p) = f (c.next p) + 1 := by
    simpa [xn, xnn] using move (c.next p)
  have zero : ∀ t, t ≠ p → t ≠ c.next p → g t = 0 := by
    intro t tp tn
    have xt := Bool.eq_false_iff.mpr (fun h => tn ((hs t).mp h))
    have eq := move t
    rw [edge.2 t tp tn, xt] at eq
    simp at eq
    exact eq.1
  refine ⟨take, give, ?_⟩
  split
  · rename_i empty
    refine ⟨by omega, ?_⟩
    intro t tn _
    by_cases tp : t = p
    · exact tp ▸ empty
    · exact zero t tp tn
  · rename_i positive
    exact ⟨Nat.pos_of_ne_zero positive, zero⟩

/-- Apply the one-column implication any number of times, including across
    the join between turns if the rows are relabelled at that join. -/
theorem propagates (bits : Nat → R → Bool) (free : Nat → R → Nat)
    (legal : ∀ i, Legal c (bits i) (free i))
    (moves : ∀ i, Transfer c (bits i) (free i) (free (i + 1)))
    (start : ∃ r, Single (bits 0) r) :
    ∀ i, ∃ r, Single (bits i) r := by
  intro i
  induction i with
  | zero => exact start
  | succ i ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨p, rfl⟩ := c.onto r
    have e := (step c (legal i) hr (moves i)).2.2
    split at e
    · exact ⟨_, (single_iff_edge c (legal (i + 1))).mpr e⟩
    · exact ⟨_, (single_iff_edge c (legal (i + 1))).mpr e⟩

end PrimeGeometry
