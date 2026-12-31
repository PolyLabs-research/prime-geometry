import Lift
import Families

/-!
# Uniqueness of the label of a blocked cycle

From any two descriptions of a state, move forward to the same block.
Both descriptions must then give the identical shorter state and gap
pattern. The least period of that pattern determines the spacing entry,
and induction on the remaining columns identifies the rest of the label.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Stride PrimeGeometry.Patterns PrimeGeometry.OrbitCount

private theorem stays {n b H : Nat} {s : Stats} {F : Q → Prop} (c : Counted n b H s F)
    {q : Q} (hq : F q) (i : Nat) : F (run step i q) := by
  induction i generalizing q with
  | zero => exact hq
  | succ i ih => exact ih (c.closed _ hq)

/-- Moving to a block puts an arbitrary family description in a form
    where its inverse is unique. Both the shorter family and the least
    period of the gap counts are preserved by this change of origin. -/
private theorem at_block
    (hc : ∀ n a, Valid n a → Counted n (columns a).sum (top a) (census n a) (Family n a))
    {n H d : Nat} {a : Label} {q : Q}
    (valid : Valid n ((H,d) :: a)) (fam : Family n ((H,d) :: a) q)
    (i : Nat) (blk : Block (run step i q)) :
    ∃ p : Phase, Fits p ∧ Block p.1 ∧ expand p = run step i q ∧
      Family (n+1-2*H) a p.1 ∧ (∀ k, run rot k p.2 = p.2 ↔ d ∣ k) := by
  rw [Valid] at valid
  obtain ⟨hH, _, le, dvd, tail⟩ := valid
  rw [Family] at fam
  obtain ⟨p, fp, mem, t, eq⟩ := fam
  have c := hc _ _ tail
  have hd := Nat.pos_of_dvd_of_pos dvd c.width
  have info := c.profile _ fp
  obtain ⟨len, sum, per⟩ := (mem_exactPatterns _ _ _ _ hd).mp mem
  have hp : Fits p := by
    refine ⟨by rw [info.width]; exact c.width, info.width.trans len.symm, ?_⟩
    rw [sum, info.level, Nat.sub_add_cancel le]
    exact hH
  have hit : run step (t + i) (expand p) = run step i q := by rw [run_add, eq]
  obtain ⟨j, time, bj⟩ := locate _ hp _ (hit.symm ▸ blk)
  rw [time, (traverse _ hp j).1] at hit
  refine ⟨run advance j p, fits_run hp j, bj, hit, ?_, ?_⟩
  · rw [phase_run]
    exact stays c fp j
  · rw [phase_run]
    intro k
    exact (shift_iff rot hd ((per d).mpr (Nat.dvd_refl d)) j k).trans (per k)

/-- Distinct valid labels are disjoint even at equal return periods. -/
theorem label_unique
    (hc : ∀ n a, Valid n a → Counted n (columns a).sum (top a) (census n a) (Family n a))
    {n : Nat} {a b : Label} {q : Q} (ha : Valid n a) (hb : Valid n b)
    (fa : Family n a q) (fb : Family n b q) : a = b := by
  induction a generalizing b n q with
  | nil =>
    cases b with
    | nil => rfl
    | cons pair b =>
      obtain ⟨H,d⟩ := pair
      have eq : 0 = H := ((hc _ _ ha).profile q fa).level.symm.trans
        ((hc _ _ hb).profile q fb).level
      rw [Valid] at hb
      exact False.elim ((Nat.ne_of_gt hb.1) eq.symm)
  | cons pair a ih =>
    obtain ⟨H,d⟩ := pair
    have info := (hc _ _ ha).profile q fa
    have heights := info.level.symm.trans ((hc _ _ hb).profile q fb).level
    cases b with
    | nil =>
      change H = 0 at heights
      rw [Valid] at ha
      exact False.elim ((Nat.ne_of_gt ha.1) heights)
    | cons pair b =>
      obtain ⟨K,e⟩ := pair
      change H = K at heights
      subst K
      obtain ⟨i, blk⟩ := info.block
      obtain ⟨p, hp, bp, ep, shortA, perA⟩ := at_block hc ha fa i blk
      obtain ⟨r, hr, br, er, shortB, perB⟩ := at_block hc hb fb i blk
      have same := expand_inj hp hr bp br (ep.trans er.symm)
      subst r
      have spacing : d = e := Nat.dvd_antisymm
        ((perA e).mp ((perB e).mpr (Nat.dvd_refl e)))
        ((perB d).mp ((perA d).mpr (Nat.dvd_refl d)))
      rw [Valid] at ha hb
      have rest := ih ha.2.2.2.2 hb.2.2.2.2 shortA shortB
      rw [spacing, rest]

end PrimeGeometry.Layers
