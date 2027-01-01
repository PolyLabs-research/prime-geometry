import SquareOffsets

/-!
# Necessary offset readings for separated raises and repeats

An identifying list must separate the proposed target from every positive
pair of cost lists of the same total, up to reordering within each list.
The rival need not have the target's numbers of raises and repeats.
-/

namespace PrimeGeometry.Squares.ReadingSharp

/-- Every tested position is in range. Agreement forces both cost lists. -/
def Identifies (k : Nat) (H V xs : List Nat) : Prop :=
  (∀ i ∈ xs, i ≤ k) ∧
  ∀ h v : List Nat, h.sum + v.sum = H.sum + V.sum →
    (∀ x ∈ h, 0 < x) → (∀ x ∈ v, 0 < x) →
    (∀ i ∈ xs, offset k h v i = offset k H V i) →
    h.Perm H ∧ v.Perm V

/-- Written in increasing order, all costs are at least two and have gaps at least two. -/
def Separated (l : List Nat) : Prop :=
  (∀ x ∈ l, 2 ≤ x) ∧ l.Pairwise (fun x y => x+2 ≤ y)

private theorem positive {l : List Nat} (sep : Separated l) :
    ∀ x ∈ l, 0 < x := fun x hx => Nat.lt_of_lt_of_le (by decide : 0 < 2) (sep.1 x hx)

private theorem reorder {l m : List Nat} (p : l.Perm m) (k i : Nat) :
    l.sum = m.sum ∧ upper i l = upper i m ∧ lower k i l = lower k i m := by
  induction p with
  | nil => simp
  | cons x _ ih => simp only [List.sum_cons, upper, lower, ih.1, ih.2.1, ih.2.2, and_self]
  | swap x y l => simp only [List.sum_cons, upper, lower]; omega
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1, ih.2.1.trans jh.2.1, ih.2.2.trans jh.2.2⟩

private theorem front {l : List Nat} {x y : Nat} (hx : x ∈ l) (hy : y ∈ l) (gap : x+2 ≤ y) :
    ∃ t, l.Perm (x :: y :: t) := by
  have mem : y ∈ l.erase x := (List.mem_erase_of_ne (by omega)).mpr hy
  exact ⟨_, (List.perm_cons_erase hx).trans ((List.perm_cons_erase mem).cons x)⟩

private theorem distinct {x y : Nat} (gap : x+2 ≤ y) (t : List Nat) :
    ¬ ((x+1) :: (y-1) :: t).Perm (x :: y :: t) := by
  intro same
  have eq := same.count_eq x
  simp only [List.count_cons, beq_iff_eq] at eq
  simp [show y-1 ≠ x by omega, show y ≠ x by omega] at eq

variable {k : Nat} {H V xs : List Nat}

/-- Restore the costs in any convenient order before making a local change. -/
private theorem rearrange {h v : List Nat} (fit : H.sum + V.sum ≤ k)
    (id : Identifies k H V xs) (ph : H.Perm h) (pv : V.Perm v) :
    h.sum + v.sum ≤ k ∧ Identifies k h v xs := by
  have eh := (reorder ph 0 0).1
  have ev := (reorder pv 0 0).1
  refine ⟨by omega, id.1, ?_⟩
  intro a b cost ha hb agree
  have same : ∀ i ∈ xs, offset k a b i = offset k H V i := by
    intro i hi
    rw [agree _ hi]
    have one := offset_identity fit (id.1 i hi)
    have two := offset_identity (k := k) (h := h) (v := v) (by omega) (id.1 i hi)
    rw [(reorder ph k i).2.1, (reorder pv k i).2.2] at one
    omega
  obtain ⟨aH, bV⟩ := id.2 a b (by omega) ha hb same
  exact ⟨aH.trans ph, bV.trans pv⟩

/-- If a rival only differs in a region P, some reading must be in P. -/
private theorem hit (fit : H.sum + V.sum ≤ k) (id : Identifies k H V xs)
    (P : Nat → Prop) (h v : List Nat) (cost : h.sum+v.sum = H.sum+V.sum)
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

/-- Splitting a raise in two forces a reading before it ends. -/
theorem first_raise {x : Nat} {t : List Nat} (hx : 2 ≤ x)
    (ph : ∀ a ∈ t, 0 < a) (pv : ∀ a ∈ V, 0 < a)
    (fit : (x::t).sum + V.sum ≤ k) (id : Identifies k (x::t) V xs) :
    ∃ i ∈ xs, i < x := by
  apply hit fit id (fun i => i < x) (1 :: (x-1) :: t) V
  · simp; omega
  · simp only [List.forall_mem_cons]; exact ⟨by decide, by omega, ph⟩
  · exact pv
  · intro same
    have := same.1.length_eq
    simp at this
  · intro i _ h
    simp [upper, h, show ¬ i < 1 by omega, show ¬ i < x-1 by omega]

/-- Splitting a repeat in two forces a reading strictly inside the last stretch. -/
theorem first_repeat {x : Nat} {t : List Nat} (hx : 2 ≤ x)
    (ph : ∀ a ∈ H, 0 < a) (pv : ∀ a ∈ t, 0 < a)
    (fit : H.sum + (x::t).sum ≤ k) (id : Identifies k H (x::t) xs) :
    ∃ i ∈ xs, 0 < k-i ∧ k-i < x := by
  apply hit fit id (fun i => 0 < k-i ∧ k-i < x) H (1 :: (x-1) :: t)
  · simp; omega
  · exact ph
  · simp only [List.forall_mem_cons]; exact ⟨by decide, by omega, pv⟩
  · intro same
    have := same.2.length_eq
    simp at this
  · intro i hi h
    simp only [lower, List.sum_cons]
    omega

/-- Moving one unit between two raises changes only their intervening positions. -/
theorem between_raises {x y : Nat} (hx : x ∈ H) (hy : y ∈ H) (gap : x+2 ≤ y)
    (ph : ∀ a ∈ H, 0 < a) (pv : ∀ a ∈ V, 0 < a)
    (fit : H.sum + V.sum ≤ k) (id : Identifies k H V xs) :
    ∃ i ∈ xs, x ≤ i ∧ i < y := by
  obtain ⟨t, perm⟩ := front hx hy gap
  obtain ⟨budget, test⟩ := rearrange fit id perm (.refl V)
  apply hit budget test (fun i => x ≤ i ∧ i < y) ((x+1) :: (y-1) :: t) V
  · simp; omega
  · simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, fun a ha => ph a (perm.symm.subset (by simp [ha]))⟩
  · exact pv
  · exact fun eq => distinct gap t eq.1
  · intro i _ outside
    by_cases lt : i < x
    · simp only [upper, ite_eq_left lt, ite_eq_left (show i < x+1 by omega),
          ite_eq_left (show i < y by omega), ite_eq_left (show i < y-1 by omega)]
      omega
    · simp [upper, lt, show ¬ i < x+1 by omega, show ¬ i < y by omega,
          show ¬ i < y-1 by omega]

/-- The repeat window excludes both endpoints. -/
theorem between_repeats {x y : Nat} (hx : x ∈ V) (hy : y ∈ V) (gap : x+2 ≤ y)
    (ph : ∀ a ∈ H, 0 < a) (pv : ∀ a ∈ V, 0 < a)
    (fit : H.sum + V.sum ≤ k) (id : Identifies k H V xs) :
    ∃ i ∈ xs, x < k-i ∧ k-i < y := by
  obtain ⟨t, perm⟩ := front hx hy gap
  obtain ⟨budget, test⟩ := rearrange fit id (.refl H) perm
  apply hit budget test (fun i => x < k-i ∧ k-i < y) H ((x+1) :: (y-1) :: t)
  · simp; omega
  · exact ph
  · simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, fun a ha => pv a (perm.symm.subset (by simp [ha]))⟩
  · exact fun eq => distinct gap t eq.2
  · intro i _ outside
    simp only [lower, List.sum_cons]
    omega

/-- A transfer from a repeat to a raise forces a reading in the middle. -/
theorem middle {b d : Nat} (hb : b ∈ H) (hd : d ∈ V) (hd2 : 2 ≤ d)
    (ph : ∀ a ∈ H, 0 < a) (pv : ∀ a ∈ V, 0 < a)
    (fit : H.sum + V.sum ≤ k) (id : Identifies k H V xs) :
    ∃ i ∈ xs, b ≤ i ∧ i+d ≤ k := by
  have h := List.perm_cons_erase hb
  have v := List.perm_cons_erase hd
  obtain ⟨budget, test⟩ := rearrange fit id h v
  apply hit budget test (fun i => b ≤ i ∧ i+d ≤ k)
    ((b+1)::H.erase b) ((d-1)::V.erase d)
  · simp; omega
  · simp only [List.forall_mem_cons]
    exact ⟨by omega, fun a ha => ph a (h.symm.subset (by simp [ha]))⟩
  · simp only [List.forall_mem_cons]
    exact ⟨by omega, fun a ha => pv a (v.symm.subset (by simp [ha]))⟩
  · intro same
    have eq := (reorder same.1 0 0).1
    simp at eq
  · intro i _ outside
    simp only [List.sum_cons] at budget
    simp only [upper, lower, List.sum_cons]
    by_cases lt : i < b
    · rw [ite_eq_left lt, ite_eq_left (show i < b+1 by omega)]
      omega
    · rw [ite_eq_right lt, ite_eq_right (show ¬ i < b+1 by omega)]
      omega

/-- Count readings along either side. The coordinate is i on the raise
side and k-i on the repeat side. Distinct intervals give distinct indices. -/
private theorem collect (key : Nat → Nat) (xs l : List Nat) (cap : Nat)
    (bound : ∀ a ∈ l, a ≤ cap)
    (edges : ∀ x ∈ l, ∀ y ∈ l, x+2 ≤ y → ∃ i ∈ xs, x ≤ key i ∧ key i < y)
    (gaps : l.Pairwise (fun x y => x+2 ≤ y)) (lo : Nat)
    (start : ∀ a t, l = a :: t → ∃ i ∈ xs, lo ≤ key i ∧ key i < a) :
    ∃ ys : List Nat, ys ⊆ xs ∧ ys.Nodup ∧ ys.length = l.length ∧
      ∀ i ∈ ys, lo ≤ key i ∧ key i < cap := by
  induction l generalizing lo with
  | nil => exact ⟨[], by simp⟩
  | cons a t ih =>
    obtain ⟨i, im, hi, lt⟩ := start a t rfl
    obtain ⟨gap, rest⟩ := List.pairwise_cons.mp gaps
    obtain ⟨ys, sub, nd, len, good⟩ := ih
      (fun x mx => bound x (List.mem_cons_of_mem a mx))
      (fun x mx y my => edges x (List.mem_cons_of_mem a mx) y (List.mem_cons_of_mem a my))
      rest a (by
        intro b u eq
        have mb : b ∈ t := by simp [eq]
        exact edges a (by simp) b (by simp [mb]) (gap b mb))
    refine ⟨i :: ys, List.cons_subset.mpr ⟨im, sub⟩, List.nodup_cons.mpr ⟨?_, nd⟩,
      by simp [len], ?_⟩
    · intro m
      have := good i m
      omega
    · intro j mj
      rcases List.mem_cons.mp mj with rfl | m
      · have := bound a (by simp)
        omega
      · have := good j m
        omega

/-- If no raise is present, use a new unit raise. -/
theorem middle_no_raises {d : Nat} (hd : d ∈ V) (hd2 : 2 ≤ d)
    (pv : ∀ a ∈ V, 0 < a) (fit : ([] : List Nat).sum + V.sum ≤ k)
    (id : Identifies k [] V xs) : ∃ i ∈ xs, i+d ≤ k := by
  have v := List.perm_cons_erase hd
  obtain ⟨budget, test⟩ := rearrange fit id (.refl []) v
  apply hit budget test (fun i => i+d ≤ k) [1] ((d-1)::V.erase d)
  · simp; omega
  · simp
  · simp only [List.forall_mem_cons]
    exact ⟨by omega, fun a ha => pv a (v.symm.subset (by simp [ha]))⟩
  · intro same
    have := same.1.length_eq
    simp at this
  · intro i _ outside
    simp only [List.sum_cons, List.sum_nil] at budget
    simp only [upper, lower, List.sum_cons]
    rw [ite_eq_right (show ¬ i < 1 by omega)]
    omega

private theorem left_readings {b : Nat} (bound : ∀ a ∈ H, a ≤ b)
    (sepH : Separated H) (pv : ∀ a ∈ V, 0 < a)
    (fit : H.sum + V.sum ≤ k) (id : Identifies k H V xs) :
    ∃ ys : List Nat, ys ⊆ xs ∧ ys.Nodup ∧ ys.length = H.length ∧
      ∀ i ∈ ys, 0 ≤ i ∧ i < b := by
  have ph := positive sepH
  apply collect (fun j => j) xs H b bound
    (fun _ mx _ my gap => between_raises mx my gap ph pv fit id) sepH.2 0
  intro a t eq
  subst H
  obtain ⟨m, mem, lt⟩ := first_raise (sepH.1 a (by simp))
    (fun x hx => ph x (by simp [hx])) pv fit id
  exact ⟨m, mem, Nat.zero_le _, lt⟩

/-- The repeat list alone needs to be nonempty to force a middle reading. -/
theorem necessary_with_repeats (vne : V ≠ [])
    (sepH : Separated H) (sepV : Separated V)
    (fit : H.sum + V.sum ≤ k) (id : Identifies k H V xs) :
    H.length + V.length + 1 ≤ xs.length := by
  have ph := positive sepH
  have pv := positive sepV
  let d := V.max vne
  have hd : d ∈ V := List.max_mem vne
  have bridge : ∃ i ∈ xs, (∀ x ∈ H, x ≤ i) ∧ i+d ≤ k := by
    by_cases hne : H = []
    · subst H
      obtain ⟨i, im, right⟩ := middle_no_raises hd (sepV.1 _ hd) pv fit id
      exact ⟨i, im, by simp, right⟩
    · obtain ⟨i, im, left, right⟩ :=
        middle (List.max_mem hne) hd (sepV.1 _ hd) ph pv fit id
      exact ⟨i, im, fun _ mx => Nat.le_trans (List.le_max_of_mem mx) left, right⟩
  obtain ⟨i, im, left, right⟩ := bridge
  obtain ⟨ys, subY, ndY, lenY, low⟩ := left_readings left sepH pv fit id
  obtain ⟨zs, subZ, ndZ, lenZ, high⟩ := collect (fun j => k-j) xs V d
    (fun _ mx => List.le_max_of_mem mx)
    (fun _ mx _ my gap => by
      obtain ⟨m, mem, gt, lt⟩ := between_repeats mx my gap ph pv fit id
      exact ⟨m, mem, Nat.le_of_lt gt, lt⟩)
    sepV.2 0 (by
      intro a t eq
      subst V
      obtain ⟨m, mem, gt, lt⟩ := first_repeat (sepV.1 a (by simp))
        ph (fun x hx => pv x (by simp [hx])) fit id
      exact ⟨m, mem, Nat.le_of_lt gt, lt⟩)
  have nd : (i :: (ys ++ zs)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨ndY, ndZ, ?_⟩⟩
    · intro m
      rcases List.mem_append.mp m with my | mz
      · have := low i my
        omega
      · have := high i mz
        omega
    · intro x mx y my
      have := low x mx
      have := high y my
      omega
  have sub : i :: (ys ++ zs) ⊆ xs := by
    simp [List.cons_subset, im, subY, subZ]
  simpa [lenY, lenZ] using nd.length_le_of_subset sub

/-- A separate reading for every raise and repeat, and one more in the middle. -/
theorem necessary (_hne : H ≠ []) (vne : V ≠ [])
    (sepH : Separated H) (sepV : Separated V)
    (fit : H.sum + V.sum ≤ k) (id : Identifies k H V xs) :
    H.length + V.length + 1 ≤ xs.length :=
  necessary_with_repeats vne sepH sepV fit id

/-- Sorting the two lists before applying the bound does not affect the result. -/
theorem necessary_perm {H' V' : List Nat} (h : H.Perm H') (v : V.Perm V')
    (vne : V' ≠ []) (sepH : Separated H') (sepV : Separated V')
    (fit : H.sum + V.sum ≤ k) (id : Identifies k H V xs) :
    H.length + V.length + 1 ≤ xs.length := by
  obtain ⟨budget, test⟩ := rearrange fit id h v
  rw [h.length_eq, v.length_eq]
  exact necessary_with_repeats vne sepH sepV budget test

/-- Without repeats, the split and transfer rivals still force one reading per raise. -/
theorem necessary_raises (sepH : Separated H)
    (fit : H.sum ≤ k) (id : Identifies k H [] xs) :
    H.length ≤ xs.length := by
  obtain ⟨ys, subY, ndY, lenY, _⟩ := left_readings (b := H.sum) (fun _ hx => cost_le hx)
    sepH (by simp) (by simpa using fit) id
  rw [← lenY]
  exact ndY.length_le_of_subset subY

end PrimeGeometry.Squares.ReadingSharp
