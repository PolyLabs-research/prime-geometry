import Readings

/-!
# A forced middle reading and dependence on height

Every nonempty repeat list forces a reading after the last raise has
ended and before any repeat is clipped. A single extra row can change
the exact minimum, even when both cost lists stay the same.
-/

namespace PrimeGeometry.Squares.ReadingHeight

open ReadingSharp (Identifies)
open Readings (Minimum)

variable {k : Nat} {H V xs : List Nat}

private theorem upper_perm {h h' : List Nat} (p : h.Perm h') (i : Nat) :
    upper i h = upper i h' := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [upper, upper, ih]
  | swap x y l => simp only [upper]; omega
  | trans _ _ ih jh => exact ih.trans jh

/-- Grow a largest raise, or insert a unit raise when there are none. -/
private theorem grow (ph : ∀ a ∈ H, 0 < a) :
    ∃ h : List Nat, (∀ a ∈ h, 0 < a) ∧ h.sum = H.sum + 1 ∧
      ∀ i, ¬ (∀ a ∈ H, a ≤ i) → upper i h = upper i H + 2 := by
  by_cases empty : H = []
  · subst H
    exact ⟨[1], by simp⟩
  let b := H.max empty
  have mem : b ∈ H := List.max_mem empty
  have p := List.perm_cons_erase mem
  refine ⟨(b+1)::H.erase b, ?_, ?_, ?_⟩
  · rw [List.forall_mem_cons]
    exact ⟨by omega, fun a m => ph a (List.mem_of_mem_erase m)⟩
  · rw [p.sum_nat, List.sum_cons, List.sum_cons]
    omega
  · intro i active
    have lt : i < b := Nat.lt_of_not_ge (fun le =>
      active (fun _ m => Nat.le_trans (List.le_max_of_mem m) le))
    rw [upper_perm p, upper, upper, ite_eq_left (show i < b+1 by omega), ite_eq_left lt]
    omega

/-- The last unit of a repeat may be moved into a raise by deleting
    the repeat altogether. This also handles the case of no raises. -/
private theorem unit_repeat {v : List Nat} (ph : ∀ a ∈ H, 0 < a)
    (pv : ∀ d ∈ v, 0 < d) (fit : H.sum + (1::v).sum ≤ k)
    (id : Identifies k H (1::v) xs) :
    ∃ i ∈ xs, (∀ a ∈ H, a ≤ i) ∧ i+1 ≤ k := by
  obtain ⟨h, pos, cost, active⟩ := grow ph
  have eq : h.sum + v.sum = H.sum + (1::v).sum := by rw [List.sum_cons]; omega
  apply Classical.byContradiction
  intro miss
  have same : h.Perm H := by
    refine (id.2 h v eq pos pv ?_).1
    intro i mem
    have valid := id.1 i mem
    have a := offset_identity fit valid
    have b := offset_identity (k := k) (h := h) (v := v) (by omega) valid
    rw [List.sum_cons, lower] at a
    rw [List.sum_cons] at fit
    by_cases endpt : i = k
    · have u := (upper_zero i H).mpr (fun _ m => by have := cost_le m; omega)
      have w := (upper_zero i h).mpr (fun _ m => by have := cost_le m; omega)
      omega
    · have u := active i (fun all => miss ⟨i,mem,all,by omega⟩)
      omega
  have := same.sum_nat
  omega

/-- Every identifying list hits the closed interval from the largest
    raise (or zero) to k minus the largest repeat, including unit costs. -/
theorem forced_middle (vne : V ≠ []) (ph : ∀ a ∈ H, 0 < a)
    (pv : ∀ d ∈ V, 0 < d) (fit : H.sum + V.sum ≤ k)
    (id : Identifies k H V xs) :
    ∃ i ∈ xs, (∀ a ∈ H, a ≤ i) ∧ (∀ d ∈ V, i+d ≤ k) := by
  let d := V.max vne
  have hd : d ∈ V := List.max_mem vne
  have large : ∀ x ∈ V, x ≤ d := fun _ m => List.le_max_of_mem m
  suffices ∃ i ∈ xs, (∀ a ∈ H, a ≤ i) ∧ i+d ≤ k by
    obtain ⟨i, mem, l, r⟩ := this
    exact ⟨i, mem, l, fun x m => by have := large x m; omega⟩
  by_cases big : 2 ≤ d
  · by_cases empty : H = []
    · subst H
      obtain ⟨i, mem, r⟩ := ReadingSharp.middle_no_raises hd big pv fit id
      exact ⟨i, mem, by simp, r⟩
    · obtain ⟨i, mem, l, r⟩ := ReadingSharp.middle (List.max_mem empty) hd big ph pv fit id
      exact ⟨i, mem, fun _ m => Nat.le_trans (List.le_max_of_mem m) l, r⟩
  · have one : d = 1 := by have := pv d hd; omega
    rw [one]
    cases V with
    | nil => contradiction
    | cons a v =>
      have eq : a = 1 := by
        have := large a (by simp)
        have := pv a (by simp)
        omega
      subst a
      exact unit_repeat ph (fun x m => pv x (by simp [m])) fit id

/-- At full budget the rival with only the repeat d+1 agrees at every
    positive position. Position zero detects the missing unit raise. -/
theorem zero_forced {d : Nat} (id : Identifies (d+1) [1] [d] xs) : 0 ∈ xs := by
  apply Classical.byContradiction
  intro miss
  have bad : ([] : List Nat).Perm [1] := by
    refine (id.2 [] [d+1] (by simp; omega) (by simp) (by simp) ?_).1
    intro i mem
    have valid := id.1 i mem
    have pos : ¬ i < 1 := by
      intro lt
      have eq : i = 0 := by omega
      exact miss (eq ▸ mem)
    have a := offset_identity (k := d+1) (h := [1]) (v := [d]) (by simp; omega) valid
    have b := offset_identity (k := d+1) (h := []) (v := [d+1]) (by simp) valid
    simp only [upper, lower, List.sum_cons, List.sum_nil, ite_eq_right pos] at a b
    omega
  have := bad.length_eq
  simp at this

private theorem two_forced {d : Nat} (big : 2 ≤ d) (fit : 1+d ≤ k)
    (id : Identifies k [1] [d] xs) :
    ∃ i ∈ xs, ∃ j ∈ xs, 1 ≤ i ∧ i < j := by
  have ph : ∀ a ∈ [1], 0 < a := by simp
  have pv : ∀ a ∈ [d], 0 < a := by simp; omega
  have budget : [1].sum + [d].sum ≤ k := by simpa using fit
  obtain ⟨i, im, l, r⟩ := ReadingSharp.middle (b := 1) (by simp) (by simp) big ph pv budget id
  obtain ⟨j, jm, _, _⟩ := ReadingSharp.first_repeat big ph (by simp) budget id
  exact ⟨i,im,j,jm,l,by omega⟩

/-- For a unit raise and a single repeat of cost at least two, three
    readings are necessary and sufficient whenever the total equals k. -/
theorem tight {d : Nat} (big : 2 ≤ d) : Minimum (d+1) [1] [d] 3 := by
  have low : ∀ xs, Identifies (d+1) [1] [d] xs → 3 ≤ xs.length := by
    intro xs id
    have first := zero_forced id
    obtain ⟨i, im, j, jm, l, lt⟩ := two_forced big (by omega) id
    have nd : [0,i,j].Nodup := by simp; omega
    exact nd.length_le_of_subset (by simp [List.cons_subset,first,im,jm])
  obtain ⟨xs, id, len⟩ := Readings.sufficient (k := d+1) (H := [1]) (V := [d])
    (by simp; omega) (by simp) (by simp; omega)
  exact ⟨⟨xs, id, Nat.le_antisymm (by simpa [Readings.bound] using len) (low xs id)⟩, low⟩

theorem height_three : Minimum 3 [1] [2] 3 := tight (d := 2) (by decide)

/-- After position one every surviving raise weighs at least three.
    A fall of just two must therefore come from clipping a repeat. -/
private theorem upper_drop {i : Nat} (hi : 1 ≤ i) (h : List Nat) :
    upper 1 h = upper i h ∨ upper i h + 3 ≤ upper 1 h := by
  induction h with
  | nil => exact .inl rfl
  | cons x t ih =>
    simp only [upper]
    split <;> split <;> omega

private theorem one_sum {h : List Nat} (ph : ∀ x ∈ h, 0 < x) (total : h.sum = 1) :
    h = [1] := by
  cases h with
  | nil => simp at total
  | cons a t =>
    have := ph a (by simp)
    cases t with
    | nil => simp at total; rw [total]
    | cons b u =>
      have := ph b (by simp)
      simp only [List.sum_cons] at total
      omega

/-- With one spare row or more, no repeat of any rival is clipped
    at position one. At cap d−1 the target loses exactly two units.
    This forces the repeat d, leaving one unit for the raise. -/
theorem slack_positions {d : Nat} (big : 2 ≤ d) (room : d+2 ≤ k) :
    Identifies k [1] [d] [1,k-(d-1)] := by
  refine ⟨by simp; omega, ?_⟩
  intro h v cost ph pv agree
  have target : [1].sum + [d].sum ≤ k := by simp; omega
  have fit : h.sum + v.sum ≤ k := by omega
  have total : h.sum + v.sum = 1+d := by simpa using cost
  have zero := (lower_zero k 1 v).mpr (fun x m => by have := cost_le m; omega)
  have first := offset_identity fit (i := 1) (by omega)
  have start := offset_identity target (i := 1) (by omega)
  rw [agree 1 (by simp), zero] at first
  simp [upper,lower,show 1+d-k = 0 by omega] at start
  let i := k-(d-1)
  have cap : i+(d-1) = k := by unfold i; omega
  have second := offset_identity fit (i := i) (by omega)
  have finish := offset_identity target (i := i) (by omega)
  rw [agree i (by simp [i])] at second
  simp only [List.sum_cons,List.sum_nil,upper,lower,ite_eq_right (show ¬ i < 1 by omega)] at finish
  have drop := upper_drop (i := i) (by omega) h
  have loss : lower k i v = 2 := by omega
  have mem : d ∈ v := by
    apply Classical.byContradiction
    intro miss
    have none := (lower_zero k i v).mpr (by
      intro x m
      have : x ≠ d := fun eq => miss (eq ▸ m)
      have := cost_le m
      omega)
    omega
  have bound := cost_le mem
  have perm := List.perm_cons_erase mem
  have sum := perm.sum_nat
  rw [List.sum_cons] at sum
  have rest : v.erase d = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro x m
    have := cost_le m
    have := pv x (List.mem_of_mem_erase m)
    omega)
  rw [rest] at perm
  rw [one_sum ph (by omega)]
  exact ⟨.refl _,perm⟩

theorem slack {d : Nat} (big : 2 ≤ d) (room : d+2 ≤ k) : Minimum k [1] [d] 2 := by
  refine ⟨⟨_, slack_positions big room, rfl⟩, ?_⟩
  intro xs id
  obtain ⟨i, im, j, jm, _, lt⟩ := two_forced big (by omega) id
  have nd : [i,j].Nodup := by simp; omega
  exact nd.length_le_of_subset (by simp [List.cons_subset,im,jm])

theorem two_positions (room : 4 ≤ k) : Identifies k [1] [2] [1,k-1] :=
  slack_positions (d := 2) (by decide) room

theorem height_four_or_more (room : 4 ≤ k) : Minimum k [1] [2] 2 :=
  slack (d := 2) (by decide) room

end PrimeGeometry.Squares.ReadingHeight
