import Catalog
import Totals
import Reduction
import TurnCount

/-!
# Exact return times under insertion

Only a survivor can be blocked. Following the walk to any block therefore
recovers a unique cut on the shorter walk and the exact phase of the
rotating gaps. This rules out all earlier returns of the expanded queue.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Stride PrimeGeometry.Probe PrimeGeometry.Elimination
open PrimeGeometry.Patterns PrimeGeometry.OrbitCount

private theorem traverse_pairs (a : Nat) (q : Q) (w : List Bool) (pos : 0 < q.1.length)
    (h : q.1 ++ blocks false true a = blocks true false a ++ w) :
    run step (2*a) q = (w,q.2) ∧ total step edge (2*a) q = a ∧
    (∀ i, i < 2*a → ¬Block (run step i q)) ∧ (0 < a → front q = true) := by
  induction a generalizing q with
  | zero =>
    simp [blocks] at h
    simp [run, total, ← h]
  | succ a ih =>
    obtain ⟨x,h₁,f⟩ := read_step q.1 q.2 true
      (false :: (blocks true false a ++ w)) (true :: blocks false true a) pos h
    change front q = true at x
    change (step q).2 = q.2 + 1 at f
    have pos' : 0 < (step q).1.length := by rwa [step_length pos]
    have h₂ : (step q).1 ++ ((visit (step q).2 false).1 :: blocks false true a) =
        false :: (blocks true false a ++ w) := by rw [f]; exact h₁
    obtain ⟨y,h₃,g⟩ := read_step _ _ _ _ _ pos' h₂
    change front (step q) = false at y
    change (step (step q)).2 = (visit (step q).2 false).2 at g
    rw [f] at g
    change (step (step q)).2 = q.2 at g
    obtain ⟨ends, count, inside, _⟩ := ih (step (step q)) (by rwa [step_length pos']) h₃
    rw [show 2*(a+1) = 2*a+1+1 by omega, run, run, ends, g, total, total, count]
    refine ⟨rfl, ?_, ?_, fun _ => x⟩
    · simp [edge, x, y, peak, Nat.add_comm]
    · intro i hi
      match i with
      | 0 => simp [run,Block,x]
      | 1 => simp [run,Block,f]
      | j+2 => exact inside j (by omega)

theorem one_group (p : Phase) (hp : Fits p) :
    run step (2 * inserts p + 1) (expand p) = expand (advance p) ∧
    total step edge (2 * inserts p + 1) (expand p) = inserts p ∧
    ∀ i, 0 < i → i < 2 * inserts p + 1 → ¬Block (run step i (expand p)) := by
  obtain ⟨_,h,f⟩ := read_step (expand p).1 (expand p).2 (front p.1)
    (blocks true false (inserts p) ++ (expand (advance p)).1)
    (blocks false true (inserts p)) hp.long (splice p hp)
  change (step (expand p)).2 = (expand (advance p)).2 at f
  obtain ⟨ends,count,inside,first⟩ := traverse_pairs (inserts p) (step (expand p))
    (expand (advance p)).1 (by rw [step_length hp.long]; exact hp.long) h
  have e : edge (expand p) = 0 := by
    unfold edge
    rw [expanded_front p hp]
    by_cases a : 0 < inserts p
    · simp [first a, peak]
    · have he : edge p.1 = 0 := by unfold inserts at a; omega
      have eq : step (expand p) = expand (advance p) := by
        rw [show inserts p = 0 by omega] at ends
        simpa [f,run] using ends
      rw [eq, expanded_front _ hp.next]
      exact he
  rw [run, ends, f, total, count, e, Nat.zero_add]
  refine ⟨rfl,rfl,?_⟩
  rintro (_|i) hi lt
  · omega
  · exact inside i (by omega)

def clock (p : Phase) (k : Nat) := k + 2 * total advance inserts k p

theorem clock_next (p : Phase) (k : Nat) :
    clock p (k+1) = 2 * inserts p + 1 + clock (advance p) k := by
  simp only [clock, total]; omega

theorem clock_mono (p : Phase) {k l : Nat} (h : k ≤ l) : clock p k ≤ clock p l := by
  have eq := total_add advance inserts k (l-k) p
  rw [Nat.add_sub_of_le h] at eq
  unfold clock
  omega

theorem fits_run {p : Phase} (hp : Fits p) (k : Nat) : Fits (run advance k p) := by
  induction k generalizing p with
  | zero => exact hp
  | succ k ih => exact ih hp.next

theorem phase_run (p : Phase) (k : Nat) :
    run advance k p = (run step k p.1,run rot k p.2) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact ih (advance p)

/-- Every shorter visit lifts, and the sum of insertions is exactly the
    descent count in that part of the expanded stream. -/
theorem traverse (p : Phase) (hp : Fits p) (k : Nat) :
    run step (clock p k) (expand p) = expand (run advance k p) ∧
    total step edge (clock p k) (expand p) = total advance inserts k p := by
  induction k generalizing p with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨ends,count,_⟩ := one_group p hp
    rw [clock_next, run_add, total_add, ends, count, run, total]
    exact ⟨(ih _ hp.next).1, congrArg (inserts p + ·) (ih _ hp.next).2⟩

/-- A block in the expanded walk must lie exactly on a group boundary. -/
theorem locate (p : Phase) (hp : Fits p) (t : Nat) (hb : Block (run step t (expand p))) :
    ∃ k, t = clock p k ∧ Block (run advance k p).1 := by
  induction t using Nat.strongRecOn generalizing p with
  | ind t ih =>
    by_cases zero : t = 0
    · subst t
      exact ⟨0, rfl, (expanded_block p hp).mp hb⟩
    obtain ⟨ends,_,inside⟩ := one_group p hp
    have le : 2 * inserts p + 1 ≤ t := by
      exact Nat.le_of_not_gt fun h => inside t (by omega) h hb
    let s := t - (2 * inserts p + 1)
    have eq : t = 2 * inserts p + 1 + s := by unfold s; omega
    rw [eq,run_add,ends] at hb
    obtain ⟨k,hk,bk⟩ := ih s (by omega) _ hp.next hb
    exact ⟨k+1,by rw [clock_next, ← hk, ← eq],bk⟩

theorem aligned {p r : Phase} (hp : Fits p) (hr : Fits r) (br : Block r.1) (t : Nat)
    (eq : run step t (expand p) = expand r) :
    ∃ k, t = clock p k ∧ run advance k p = r := by
  have hb := (expanded_block r hr).mpr br
  rw [← eq] at hb
  obtain ⟨k, hk, bk⟩ := locate p hp t hb
  rw [hk,(traverse _ hp k).1] at eq
  exact ⟨k,hk,expand_inj (fits_run hp k) hr bk br eq⟩

theorem phase_period (p : Phase) (L d : Nat)
    (qper : ∀ k, run step k p.1 = p.1 ↔ L ∣ k)
    (mper : ∀ k, run rot k p.2 = p.2 ↔ d ∣ k) (k : Nat) :
    run advance k p = p ↔ Nat.lcm L d ∣ k := by
  rw [phase_run, Prod.mk.injEq]
  exact joint_period _ _ L d qper mper k

/-- A common shift of the shorter walk and the pattern always advances
    the expanded walk. Conversely, follow any alleged coincidence up to
    the next block to identify both phases, then return to the cut. -/
theorem same_cycle {p r : Phase} (hp : Fits p) (hr : Fits r)
    (br : ∃ i, Block (run step i r.1)) {P : Nat} (hP : 0 < P)
    (closed : run advance P r = r) :
    (∃ t, run step t (expand p) = expand r) ↔ ∃ k, run advance k p = r := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨i, bi⟩ := br
    have hit : run step (t + clock r i) (expand p) = expand (run advance i r) := by
      rw [run_add, ht, (traverse r hr i).1]
    obtain ⟨k,_,e⟩ := aligned hp (fits_run hr i) (by rw [phase_run]; exact bi) _ hit
    obtain ⟨j,hj⟩ := go_back advance hP closed i
    exact ⟨k+j, by rw [run_add,e,hj]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨clock p k,(traverse p hp k).1⟩

/-- The least common period lifts to the *first* return. We can start
    the proof at any phase, since shifting to a block leaves both the
    return times and the total length of a full period unchanged. -/
theorem lift_period (p : Phase) (hp : Fits p) (bp : ∃ i, Block (run step i p.1))
    (P : Nat) (hP : 0 < P) (per : ∀ k, run advance k p = p ↔ P ∣ k) :
    ∀ k, run step k (expand p) = expand p ↔ clock p P ∣ k := by
  have closed := (per P).mpr (Nat.dvd_refl P)
  have done := (traverse _ hp P).1
  rw [closed] at done
  apply return_iff _ _ _ (by unfold clock; omega) done
  intro t ht lt ret
  obtain ⟨i,bi⟩ := bp
  let r := run advance i p
  have hr : Fits r := fits_run hp i
  have br : Block r.1 := by unfold r; rw [phase_run]; exact bi
  have ret' : run step t (expand r) = expand r := by
    unfold r
    rw [← (traverse p hp i).1, ← run_add, Nat.add_comm, run_add, ret]
  obtain ⟨k,tk,hk⟩ := aligned hr hr br t ret'
  have pos : 0 < k := by
    cases k
    · rw [tk] at ht; exact False.elim (Nat.lt_irrefl 0 ht)
    · omega
  have dvd := (per k).mp ((shift_iff advance hP closed i k).mp hk)
  have le := clock_mono r (Nat.le_of_dvd pos dvd)
  have eq : clock r P = clock p P := by unfold clock r; rw [total_shift _ _ closed i]
  omega

/-- The deletion height can be read at any cut, by moving to a block. -/
theorem lift_height (p : Phase) (hp : Fits p) (bp : ∃ i, Block (run step i p.1)) :
    height (expand p) = p.2.sum + height p.1 := by
  obtain ⟨i,bi⟩ := bp
  have b : Block (run advance i p).1 := by rw [phase_run]; exact bi
  have s (j : Nat) (m : List Nat) : (run rot j m).sum = m.sum := by
    induction j generalizing m with
    | zero => rfl
    | succ j ih => rw [run, ih, rot_sum]
  rw [← (run_props _ hp.long (clock p i)).2.2, (traverse p hp i).1,
    expanded_height (fits_run hp i) b, phase_run]
  simp only [s, (run_props _ hp.pos i).2.2]

end PrimeGeometry.Layers
