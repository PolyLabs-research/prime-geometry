import Stride

/-!
# Counting indexed gap patterns

A pattern of width h distributes M extra insertions over h labelled gaps.
A period d dividing h forces h/d copies of a shorter weak composition.
We count these by Pascal's recurrence, then separate them according to
their least positive rotation periods. Origins are still distinguished.
-/

namespace PrimeGeometry.Patterns
open PrimeGeometry.Stride

def rot (m : List Nat) := m.drop 1 ++ m.take 1

@[simp] theorem rot_length (m : List Nat) : (rot m).length = m.length := by
  cases m <;> simp [rot]

@[simp] theorem rot_sum (m : List Nat) : (rot m).sum = m.sum := by
  cases m <;> simp [rot, Nat.add_comm]

theorem run_rot_prefix (a b : List Nat) : run rot a.length (a ++ b) = b ++ a := by
  induction a generalizing b with
  | nil => simp [run]
  | cons x a ih =>
    rw [List.length_cons, List.cons_append, run]
    change run rot a.length ((a ++ b) ++ [x]) = _
    rw [List.append_assoc, ih, List.append_assoc, List.singleton_append]

theorem run_rot_length (m : List Nat) : run rot m.length m = m := by
  simpa using run_rot_prefix m []

private theorem least_return (m : List Nat) (k : Nat) (pos : 0 < k)
    (closed : run rot k m = m) :
    ∃ d, 0 < d ∧ ∀ i, run rot i m = m ↔ d ∣ i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∀ i, 0 < i → i < k → run rot i m ≠ m
    · exact ⟨k, pos, return_iff rot m k pos closed h⟩
    · simp only [Classical.not_forall, Classical.not_not] at h
      obtain ⟨i, pi, lt, back⟩ := h
      exact ih i lt pi back

/-- A nonempty pattern has a least period, and that period divides its width. -/
theorem exists_period (m : List Nat) (hm : 0 < m.length) :
    ∃ d, 0 < d ∧ d ∣ m.length ∧ ∀ k, run rot k m = m ↔ d ∣ k := by
  obtain ⟨d, hd, spec⟩ := least_return m m.length hm (run_rot_length m)
  exact ⟨d, hd, (spec _).mp (run_rot_length m), spec⟩

/-- Increase the first coordinate of a nonempty tuple. -/
private def raiseHead : List Nat → List Nat
  | [] => []
  | x :: xs => (x+1) :: xs

private theorem raiseHead_inj (x y : List Nat) (e : raiseHead x = raiseHead y) :
    x = y := by
  cases x <;> cases y <;> simp_all [raiseHead]

/-- Split at the first coordinate. A zero uses one gap, a positive
    coordinate consumes one mark and leaves the number of gaps unchanged. -/
def compositions : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _+1 => []
  | h+1, 0 => (compositions h 0).map (0 :: ·)
  | h+1, M+1 =>
      (compositions h (M+1)).map (0 :: ·) ++ (compositions (h+1) M).map raiseHead

theorem compositions_nodup (h M : Nat) : (compositions h M).Nodup := by
  induction h, M using compositions.induct with
  | case1 | case2 => simp [compositions]
  | case3 h ih => rw [compositions]; exact List.Pairwise.map _ (by simp) ih
  | case4 h M ih₁ ih₂ =>
    rw [compositions, List.nodup_append]
    refine ⟨List.Pairwise.map _ (by simp) ih₁,
            List.Pairwise.map _ (fun a b hn e => hn (raiseHead_inj a b e)) ih₂, ?_⟩
    intro a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    cases y <;> simp [raiseHead]

theorem mem_compositions (h M : Nat) (m : List Nat) :
    m ∈ compositions h M ↔ m.length = h ∧ m.sum = M := by
  induction h, M using compositions.induct generalizing m with
  | case1 | case2 => cases m <;> simp [compositions]
  | case3 h ih =>
    cases m with
    | nil => simp [compositions]
    | cons x xs => simp [compositions, ih]; grind
  | case4 h M ih₁ ih₂ =>
    rw [compositions, List.mem_append, List.mem_map, List.mem_map]
    simp only [ih₁, ih₂]
    constructor
    · rintro (⟨a, ⟨len, s⟩, rfl⟩ | ⟨a, ⟨len, s⟩, rfl⟩)
      · simp [len, s]
      · cases a <;> simp [raiseHead] at * <;> omega
    · rintro ⟨len, s⟩
      cases m with
      | nil => simp at len
      | cons x xs =>
        cases x with
        | zero => exact .inl ⟨xs, ⟨by simpa using len, by simpa using s⟩, rfl⟩
        | succ x =>
          refine .inr ⟨x :: xs, ⟨len, ?_⟩, rfl⟩
          simp only [List.sum_cons] at s ⊢
          omega

/-- Indexed patterns retained by the period test, with all earlier
    positive return times excluded. -/
def exactPatterns (h M d : Nat) : List (List Nat) :=
  (compositions h M).filter fun m =>
    decide (0 < d) && (run rot d m == m &&
      (List.range d).all fun k => k == 0 || run rot k m != m)

theorem exactPatterns_nodup (h M d : Nat) : (exactPatterns h M d).Nodup :=
  List.Pairwise.filter _ (compositions_nodup h M)

theorem mem_exactPatterns (h M d : Nat) (m : List Nat) (hd : 0 < d) :
    m ∈ exactPatterns h M d ↔
      m.length = h ∧ m.sum = M ∧ ∀ k, run rot k m = m ↔ d ∣ k := by
  simp only [exactPatterns, hd, decide_true, Bool.true_and, List.mem_filter, mem_compositions,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨⟨len, s⟩, eq, early⟩
    exact ⟨len, s, return_iff rot m d hd eq fun i hi lt =>
      (early i lt).resolve_left (by omega)⟩
  · rintro ⟨len, s, spec⟩
    refine ⟨⟨len, s⟩, (spec d).mpr (Nat.dvd_refl d), ?_⟩
    intro k lt
    by_cases hk : k = 0
    · exact .inl hk
    · exact .inr fun eq => Nat.not_le.mpr lt (Nat.le_of_dvd (by omega) ((spec k).mp eq))

/-- Ordinary binomial coefficients, defined by Pascal's triangle. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n (k+1) + binom n k

private theorem binom_above (n k : Nat) (gt : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [binom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [binom, ih (k+1) (by omega), ih k (by omega)]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom, binom_above n (n+1) (by omega), ih]

private theorem zero_compositions (h : Nat) : (compositions h 0).length = 1 := by
  induction h with
  | zero => simp [compositions]
  | succ h ih => rw [compositions, List.length_map, ih]

/-- Stars and bars with h+1 labelled positions. -/
theorem stars_and_bars (h M : Nat) :
    (compositions (h+1) M).length = binom (M+h) h := by
  induction h generalizing M with
  | zero =>
    induction M with
    | zero => rw [zero_compositions, binom]
    | succ M ih =>
      rw [compositions, compositions, List.map_nil, List.nil_append, List.length_map, ih]
      rw [binom, binom]
  | succ h ih =>
    induction M with
    | zero => rw [zero_compositions, Nat.zero_add, binom_self]
    | succ M recM =>
      rw [compositions, List.length_append, List.length_map, List.length_map, ih, recM]
      rw [Nat.add_succ (M+1) h, binom, Nat.succ_add]
      exact Nat.add_comm _ _

/-- Concatenate q identical blocks. -/
def copies (a : List Nat) : Nat → List Nat
  | 0 => []
  | q+1 => a ++ copies a q

theorem copies_length (a : List Nat) (q : Nat) : (copies a q).length = q * a.length := by
  induction q with
  | zero => simp [copies]
  | succ q ih => rw [copies, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem copies_sum (a : List Nat) (q : Nat) : (copies a q).sum = q * a.sum := by
  induction q with
  | zero => simp [copies]
  | succ q ih => rw [copies, List.sum_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem copies_inj (a b : List Nat) (q : Nat) (pos : 0 < q)
    (eq : copies a q = copies b q) : a = b := by
  have len := congrArg List.length eq
  rw [copies_length, copies_length] at len
  have same := Nat.mul_left_cancel pos len
  cases q with
  | zero => omega
  | succ q =>
    rw [copies, copies] at eq
    have take := congrArg (List.take a.length) eq
    rw [List.take_left, same, List.take_left] at take
    exact take

private theorem copies_append (a : List Nat) (q : Nat) :
    copies a q ++ a = a ++ copies a q := by
  induction q with
  | zero => simp [copies]
  | succ q ih => rw [copies, List.append_assoc, ih]

theorem copies_fixed (a : List Nat) (q : Nat) :
    run rot a.length (copies a q) = copies a q := by
  cases q with
  | zero =>
    rw [copies]
    induction a.length with
    | zero => rfl
    | succ n ih => exact ih
  | succ q => rw [copies, run_rot_prefix, copies_append]

/-- A word commuting with a block, of length q times the block length,
    is the concatenation of q copies of that block. -/
private theorem commuting (a b : List Nat) (q : Nat) (len : b.length = q * a.length)
    (comm : a ++ b = b ++ a) : b = copies a q := by
  induction q generalizing b with
  | zero => simpa [copies] using len
  | succ q ih =>
    rw [Nat.succ_mul] at len
    have take := congrArg (List.take a.length) comm
    rw [List.take_left, List.take_append_of_le_length (by omega)] at take
    have split : b = a ++ b.drop a.length := by
      simpa only [← take] using (List.take_append_drop a.length b).symm
    rw [split, List.append_assoc] at comm
    have tail := ih (b.drop a.length) (by rw [List.length_drop]; omega)
      (List.append_cancel_left comm)
    rw [split, tail, copies]

/-- The first d gaps determine every gap if a d-step rotation restores m. -/
theorem fixed_is_copies (m : List Nat) (d q : Nat) (len : m.length = q * d)
    (pos : 0 < q) (fixed : run rot d m = m) :
    (m.take d).length = d ∧ m = copies (m.take d) q := by
  have le : d ≤ m.length := by rw [len]; exact Nat.le_mul_of_pos_left d pos
  have take := List.length_take_of_le le
  have eq : run rot (m.take d).length (m.take d ++ m.drop d) = m := by
    rw [List.take_append_drop, take, fixed]
  rw [run_rot_prefix] at eq
  exact ⟨take, commuting (m.take d) m q (by rw [take, len]) (by
    calc
      m.take d ++ m = m.take d ++ (m.drop d ++ m.take d) := congrArg _ eq.symm
      _ = m ++ m.take d := by rw [← List.append_assoc, List.take_append_drop])⟩

/-- Patterns fixed by rotation through d, including shorter periods. -/
def fixedPatterns (h M d : Nat) : List (List Nat) :=
  (compositions h M).filter fun m => run rot d m == m

theorem mem_fixedPatterns (h M d : Nat) (m : List Nat) :
    m ∈ fixedPatterns h M d ↔ m.length = h ∧ m.sum = M ∧ run rot d m = m := by
  simp [fixedPatterns, mem_compositions, and_assoc]

private theorem fixed_nodup (h M d : Nat) : (fixedPatterns h M d).Nodup :=
  List.Pairwise.filter _ (compositions_nodup h M)

/-- Fixed patterns of positive width q*d are counted by single
    blocks when q divides M. Otherwise there are no such patterns. -/
theorem fixed_blocks (q M d : Nat) (pos : 0 < q) :
    (fixedPatterns (q*d) M d).length =
      if q ∣ M then (compositions d (M/q)).length else 0 := by
  split
  next div =>
    let ys := (compositions d (M/q)).map (fun a => copies a q)
    have ny : ys.Nodup := List.Pairwise.map _
      (fun a b hn e => hn (copies_inj a b q pos e)) (compositions_nodup _ _)
    have eq : ∀ m, m ∈ fixedPatterns (q*d) M d ↔ m ∈ ys := by
      intro m
      rw [mem_fixedPatterns, List.mem_map]
      constructor
      · rintro ⟨len, s, closed⟩
        obtain ⟨take, e⟩ := fixed_is_copies m d q len pos closed
        refine ⟨m.take d, (mem_compositions _ _ _).mpr ⟨take, ?_⟩, e.symm⟩
        rw [e, copies_sum] at s
        rw [← s, Nat.mul_div_cancel_left _ pos]
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨len, s⟩ := (mem_compositions _ _ _).mp ha
        exact ⟨by rw [copies_length, len], by rw [copies_sum, s, Nat.mul_div_cancel' div],
          by rw [← len]; exact copies_fixed a q⟩
    simpa only [ys, List.length_map] using
      ((List.perm_ext_iff_of_nodup (fixed_nodup _ _ _) ny).mpr eq).length_eq
  next nodiv =>
    have empty : ∀ m, m ∈ fixedPatterns (q*d) M d ↔ m ∈ ([] : List (List Nat)) := by
      intro m
      rw [mem_fixedPatterns]
      constructor
      · rintro ⟨len, s, closed⟩
        obtain ⟨_, e⟩ := fixed_is_copies m d q len pos closed
        rw [e, copies_sum] at s
        exact (nodiv ⟨_, s.symm⟩).elim
      · simp
    exact ((List.perm_ext_iff_of_nodup (fixed_nodup _ _ _) List.nodup_nil).mpr empty).length_eq

/-- B_d in the counting note. A block contains M*d/h marks. -/
def fixedCount (h M d : Nat) :=
  if h/d ∣ M then binom (M*d/h + (d-1)) (d-1) else 0

theorem fixed_count (h M d : Nat) (hh : 0 < h) (div : d ∣ h) :
    (fixedPatterns h M d).length = fixedCount h M d := by
  have hd := Nat.pos_of_dvd_of_pos div hh
  have pos := Nat.div_pos (Nat.le_of_dvd hh div) hd
  have eq := fixed_blocks (h/d) M d pos
  rw [Nat.div_mul_cancel div] at eq
  rw [eq, fixedCount]
  split
  next possible =>
    have ratio : M*d/h = M/(h/d) := by
      apply Nat.div_eq_of_eq_mul_left hh
      calc
        M*d = (M/(h/d)*(h/d))*d := by rw [Nat.div_mul_cancel possible]
        _ = M/(h/d)*h := by rw [Nat.mul_assoc, Nat.div_mul_cancel div]
    rw [ratio]
    have stars := stars_and_bars (d-1) (M/(h/d))
    rw [Nat.sub_add_cancel hd] at stars
    exact stars
  next => rfl

/-- Proper positive divisors of d. -/
def properDivisors (d : Nat) :=
  (List.range d).filter fun e => 0 < e ∧ e ∣ d

theorem mem_properDivisors (d e : Nat) :
    e ∈ properDivisors d ↔ e < d ∧ 0 < e ∧ e ∣ d := by
  simp [properDivisors]

private theorem divisors_nodup (d : Nat) : (d :: properDivisors d).Nodup := by
  rw [List.nodup_cons]
  exact ⟨by simp [mem_properDivisors], List.Pairwise.filter _ List.nodup_range⟩

private theorem mem_divisors (d e : Nat) (hd : 0 < d) :
    e ∈ d :: properDivisors d ↔ e ∣ d := by
  rw [List.mem_cons, mem_properDivisors]
  constructor
  · rintro (rfl | ⟨_, _, div⟩)
    · exact Nat.dvd_refl _
    · exact div
  · intro div
    have le := Nat.le_of_dvd hd div
    exact (Nat.eq_or_lt_of_le le).imp_right fun lt =>
      ⟨lt, Nat.pos_of_dvd_of_pos div hd, div⟩

/-- Least positive periods are unique, so the divisor classes cannot overlap. -/
theorem exact_disjoint (h M d e : Nat) (hd : 0 < d) (he : 0 < e) (m : List Nat)
    (a : m ∈ exactPatterns h M d) (b : m ∈ exactPatterns h M e) :
    d = e := by
  have sd := ((mem_exactPatterns h M d m hd).mp a).2.2
  have se := ((mem_exactPatterns h M e m he).mp b).2.2
  exact Nat.dvd_antisymm ((sd e).mp ((se e).mpr (Nat.dvd_refl _)))
    ((se d).mp ((sd d).mpr (Nat.dvd_refl _)))

/-- Splitting all fixed patterns by their actual return times is an
    exhaustive, disjoint union over the divisors of d. -/
theorem divisor_sum (h M d : Nat) (hd : 0 < d) :
    (fixedPatterns h M d).length = (exactPatterns h M d).length +
      ((properDivisors d).map fun e => (exactPatterns h M e).length).sum := by
  let ds := d :: properDivisors d
  let ys := ds.flatMap (exactPatterns h M)
  have pos : ∀ e ∈ ds, 0 < e :=
    fun e he => Nat.pos_of_dvd_of_pos ((mem_divisors d e hd).mp he) hd
  have ny : ys.Nodup := by
    refine List.pairwise_flatMap.mpr ⟨fun e _ => exactPatterns_nodup h M e, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (divisors_nodup d)
    intro a b ha hb ne m hm n hn eq
    subst n
    exact ne (exact_disjoint h M a b (pos a ha) (pos b hb) m hm hn)
  have same : ∀ m, m ∈ fixedPatterns h M d ↔ m ∈ ys := by
    intro m
    rw [mem_fixedPatterns, List.mem_flatMap]
    constructor
    · rintro ⟨len, s, closed⟩
      obtain ⟨e, he, spec⟩ := least_return m d hd closed
      exact ⟨e, (mem_divisors d e hd).mpr ((spec d).mp closed),
        (mem_exactPatterns h M e m he).mpr ⟨len, s, spec⟩⟩
    · rintro ⟨e, he, hm⟩
      obtain ⟨len, s, spec⟩ := (mem_exactPatterns h M e m (pos e he)).mp hm
      exact ⟨len, s, (spec d).mpr ((mem_divisors d e hd).mp he)⟩
  rw [((List.perm_ext_iff_of_nodup (fixed_nodup _ _ _) ny).mpr same).length_eq]
  exact List.length_flatMap

/-- N_d = B_d minus the counts of strictly shorter periods dividing d.
    This counts indexed tuples, before common rotation with a shorter walk. -/
theorem exact_count (h M d : Nat) (hh : 0 < h) (div : d ∣ h) :
    (exactPatterns h M d).length = fixedCount h M d -
      ((properDivisors d).map fun e => (exactPatterns h M e).length).sum := by
  rw [← fixed_count h M d hh div, divisor_sum h M d (Nat.pos_of_dvd_of_pos div hh)]
  omega

/-- Numerical recurrence. The calculation uses binomial coefficients
    and proper divisors only, without enumerating any gap tuples. -/
def indexedCount (h M d : Nat) : Nat :=
  if d ∣ h then
    fixedCount h M d -
      ((properDivisors d).attach.map (fun e => indexedCount h M e.val)).sum
  else 0
termination_by d
decreasing_by exact ((mem_properDivisors d e.val).mp e.property).1

/-- The numerical calculation has precisely the size of the indexed
    pattern family of the requested least period. -/
theorem indexedCount_eq (h M d : Nat) (hh : 0 < h) (div : d ∣ h) :
    indexedCount h M d = (exactPatterns h M d).length := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rw [indexedCount, ite_eq_left div, exact_count h M d hh div]
    rw [← List.attach_map_val (l := properDivisors d)
      (f := fun e => (exactPatterns h M e).length)]
    refine congrArg (fun ns : List Nat => fixedCount h M d - ns.sum) (List.map_congr_left ?_)
    intro e _
    obtain ⟨lt, _, small⟩ := (mem_properDivisors d e.val).mp e.property
    exact ih e.val lt (Nat.dvd_trans small div)

/-- A period outside the divisor list cannot be a least
    period. Both the enumeration and the arithmetic count give zero. -/
theorem outside_divisors (h M d : Nat) (nd : ¬ d ∣ h) :
    indexedCount h M d = 0 ∧ exactPatterns h M d = [] := by
  refine ⟨by rw [indexedCount, ite_eq_right nd], ?_⟩
  by_cases hd : d = 0
  · simp [hd, exactPatterns]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro m hm
  obtain ⟨len, _, spec⟩ := (mem_exactPatterns h M d m (by omega)).mp hm
  exact nd (len ▸ (spec _).mp (run_rot_length m))

theorem indexedCount_all (h M d : Nat) (hh : 0 < h) :
    indexedCount h M d = (exactPatterns h M d).length := by
  by_cases div : d ∣ h
  · exact indexedCount_eq h M d hh div
  · obtain ⟨noCount, noPatterns⟩ := outside_divisors h M d div
    rw [noCount, noPatterns, List.length_nil]

/-- The two spacings of the outer layer in the 1,301 example. -/
theorem six_gaps : indexedCount 6 2 3 = 3 ∧ indexedCount 6 2 6 = 18 := by
  decide +kernel

end PrimeGeometry.Patterns
