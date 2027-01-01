import ReadingExtension

/-!
# Transporting rivals down to a sufficiently tall staircase

Keep the early positions and the late caps fixed. Replace a rival
with excess repeat mass by a lossless one, then put the transferred
cost on one or two copies of the largest repeat. When there are no
repeats, add unit repeats instead.
-/

namespace PrimeGeometry.Squares.ReadingReverse

open ReadingChange ReadingSharp
open ReadingWindows (capped)

variable {k l p d s : Nat} {H V h v P Q : List Nat}

/-- The space above the largest repeat at the last early position
    suffices for a split transfer. With a single eligible maximum,
    the stronger height bound guarantees room for the entire transfer. -/
theorem capacity {A T : Nat} (fit : A+T ≤ l)
    (high : 3*(A+T) ≤ 2*l+14 ∨ (A+T)%2 = 0 ∧ 3*(A+T) ≤ 2*l+16)
    (dT : d ≤ T) (early : p < A)
    (shift : s+p ≤ A ∨ (2*p+2 ≤ A ∧ s < A ∧ (s+1 = A → A = 2*p+2))) :
    0 < l-p ∧ d ≤ l-p ∧ s ≤ 2*(l-p-d) ∧ (3 ≤ d → 2*d ≤ T+1 → s ≤ l-p-d) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro hd large
  by_cases tiny : T = 5
  · omega
  · omega

private theorem reorder {xs ys : List Nat} (perm : xs.Perm ys) (i : Nat) :
    upper i xs = upper i ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => rw [upper, upper, ih]
  | swap x y l => simp only [upper]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem deficit (i : Nat) (xs : List Nat) :
    upper i xs ≤ 2*xs.sum ∧ (upper i xs = 2*xs.sum → xs.sum = 0) := by
  induction xs with
  | nil => simp [upper]
  | cons x xs ih =>
    rw [List.sum_cons, upper]
    split <;> omega

/-- At the exceptional transfer size A−1 there must be precisely
    two raises, both equal to p+1. In particular A is even. -/
private theorem two (top : ∀ a ∈ H, a ≤ p+1)
    (alive : ∃ a ∈ H, p < a) (eq : upper p H = 2*s) :
    2*p+2 ≤ H.sum ∧ s < H.sum ∧ (s+1 = H.sum → H.sum = 2*p+2) := by
  obtain ⟨a, ma, pa⟩ := alive
  have ha := top a ma
  have e := List.perm_cons_erase ma
  have u := reorder e p
  rw [upper, ite_eq_left pa] at u
  have alive' : ∃ b ∈ H.erase a, p < b := by
    apply Classical.byContradiction
    intro no
    have stop := (upper_zero p (H.erase a)).mpr
      (fun b m => Nat.le_of_not_gt fun lt => no ⟨b,m,lt⟩)
    omega
  obtain ⟨b, mb, pb⟩ := alive'
  have hb := top b (List.mem_of_mem_erase mb)
  have perm := e.trans ((List.perm_cons_erase mb).cons a)
  have sum := perm.sum_nat
  rw [List.sum_cons, List.sum_cons] at sum
  have wt := reorder perm p
  rw [upper, ite_eq_left pa, upper, ite_eq_left pb] at wt
  have := deficit p ((H.erase a).erase b)
  omega

private theorem witness {t : List Nat} (ph : Pos H) (pt : Pos t)
    (save : t.sum < H.sum) (lossless : Lossless H P t)
    (small : ∀ i ∈ P, ∃ a ∈ H, i < a) (last : p = 0 ∨ p ∈ P)
    (maximal : ∀ i ∈ P, i ≤ p) (early : p < H.sum) :
    ∃ u : List Nat, Pos u ∧ u.sum < H.sum ∧ Lossless H P u ∧
      (H.sum-u.sum+p ≤ H.sum ∨
        (2*p+2 ≤ H.sum ∧ H.sum-u.sum < H.sum ∧
          (H.sum-u.sum+1 = H.sum → H.sum = 2*p+2))) := by
  by_cases large : ∃ a ∈ H, p+1 < a
  · obtain ⟨a, ma, gap⟩ := large
    have perm := List.perm_cons_erase ma
    have sum := perm.sum_nat
    rw [List.sum_cons] at sum
    refine ⟨(a-1)::H.erase a, ?_, ?_, ?_, Or.inl ?_⟩
    · exact List.forall_mem_cons.mpr ⟨by omega, fun _ m => ph _ (List.mem_of_mem_erase m)⟩
    · rw [List.sum_cons]; omega
    · intro i m
      have := maximal i m
      rw [reorder perm, upper, ite_eq_left (show i < a-1 by omega),
        upper, ite_eq_left (show i < a by omega), List.sum_cons]
      omega
    · rw [List.sum_cons]; omega
  refine ⟨t, pt, save, lossless, ?_⟩
  by_cases le : p ≤ t.sum
  · exact Or.inl (by omega)
  have mem : p ∈ P := last.resolve_left (by omega)
  have stop := (upper_zero p t).mpr (fun _ m => by have := cost_le m; omega)
  have := lossless p mem
  exact Or.inr (two (fun a m => Nat.le_of_not_gt fun lt => large ⟨a,m,lt⟩)
    (small p mem) (by omega))

private theorem cap_perm {xs ys : List Nat} (perm : xs.Perm ys) (j : Nat) :
    capped j xs = capped j ys := (perm.map (fun x => min j x)).sum_nat

private theorem cap_cons (j x : Nat) (xs : List Nat) :
    capped j (x::xs) = min j x + capped j xs := by simp [capped]

/-- Spend the transfer on at most two maximum repeats, or add ones
    when the reference repeat list is empty. -/
theorem place {B : Nat} (pv : Pos V) (cap : ∀ x ∈ V, x ≤ d)
    (shape : d = 0 ∨ d ∈ V)
    (room : 0 < B ∧ d ≤ B ∧ s ≤ 2*(B-d) ∧ (V.count d = 1 → s ≤ B-d)) :
    ∃ w : List Nat, Pos w ∧ w.sum = V.sum + s ∧ (∀ x ∈ w, x ≤ B) ∧
      ∀ j ≤ d, capped j w = capped j V := by
  rcases shape with rfl | mem
  · have empty : V = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro x m
      have := cap x m
      have := pv x m
      omega)
    refine ⟨List.replicate s 1, ?_, ?_, ?_, ?_⟩
    · intro x m
      exact (List.mem_replicate.mp m).2 ▸ (by decide : 0 < (1 : Nat))
    · simp [List.sum_replicate_nat, empty]
    · intro x m
      have := (List.mem_replicate.mp m).2
      omega
    · intro j le
      have : j = 0 := by omega
      simp [this, empty, capped, List.sum_replicate_nat]
  have pos := pv _ mem
  have perm := List.perm_cons_erase mem
  have tail : ∀ x ∈ V.erase d, x ≤ B := by
    intro x m
    have := cap x (List.mem_of_mem_erase m)
    omega
  by_cases many : 2 ≤ V.count d
  · have again : d ∈ V.erase d := by
      rw [← List.count_pos_iff, List.count_erase_self]
      omega
    have pair := perm.trans ((List.perm_cons_erase again).cons d)
    let a := min s (B-d)
    have ha : a ≤ s := Nat.min_le_left _ _
    have ha' : a ≤ B-d := Nat.min_le_right _ _
    have hb : s-a ≤ B-d := by unfold a; omega
    refine ⟨(d+a)::(d+(s-a))::(V.erase d).erase d, ?_, ?_, ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_cons.mpr
        ⟨by omega, fun _ m => pv _ (List.mem_of_mem_erase (List.mem_of_mem_erase m))⟩⟩
    · rw [pair.sum_nat]
      simp only [List.sum_cons]
      omega
    · exact List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_cons.mpr
        ⟨by omega, fun _ m => tail _ (List.mem_of_mem_erase m)⟩⟩
    · intro j le
      rw [cap_perm pair]
      simp only [cap_cons]
      omega
  · have positive := List.count_pos_iff.mpr mem
    have enough := room.2.2.2 (by omega)
    refine ⟨(d+s)::V.erase d, ?_, ?_, ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨by omega, fun _ m => pv _ (List.mem_of_mem_erase m)⟩
    · rw [perm.sum_nat, List.sum_cons, List.sum_cons]; omega
    · exact List.forall_mem_cons.mpr ⟨by omega, tail⟩
    · intro j le
      rw [cap_perm perm, cap_cons, cap_cons]; omega

/-- In the window setting the unique-maximum case implies the size
    conditions needed by the arithmetic bound. -/
theorem extend {B : Nat} (pv : Pos V) (cap : ∀ x ∈ V, x ≤ d)
    (shape : d = 0 ∨ (d ∈ V ∧ (2 ≤ V.count d ∨ (3 ≤ d ∧ 2*d ≤ V.sum+1))))
    (room : 0 < B ∧ d ≤ B ∧ s ≤ 2*(B-d) ∧ (3 ≤ d → 2*d ≤ V.sum+1 → s ≤ B-d)) :
    ∃ w : List Nat, Pos w ∧ w.sum = V.sum + s ∧ (∀ x ∈ w, x ≤ B) ∧
      ∀ j ≤ d, capped j w = capped j V := by
  apply place pv cap (shape.imp_right And.left)
  refine ⟨room.1, room.2.1, room.2.2.1, ?_⟩
  intro count
  rcases shape with rfl | ⟨_, many | one⟩
  · have := pv 0 (List.count_pos_iff.mp (by omega))
    omega
  · omega
  · exact room.2.2.2 one.1 one.2

/-- Once l has enough room, a certificate at l rules out any rival with
    a larger repeat total, even one found at a taller height k. -/
theorem bound (strip : Strip) (fit : H.sum+V.sum ≤ k) (fitL : H.sum+V.sum ≤ l)
    (high : 3*(H.sum+V.sum) ≤ 2*l+14 ∨
      (H.sum+V.sum)%2 = 0 ∧ 3*(H.sum+V.sum) ≤ 2*l+16)
    (ph : Pos H) (pv : Pos V) (small : ∀ i ∈ P, ∃ a ∈ H, i < a)
    (cap : ∀ d' ∈ V, d' ≤ d) (dT : d ≤ V.sum)
    (shape : d = 0 ∨ (d ∈ V ∧ (2 ≤ V.count d ∨ (3 ≤ d ∧ 2*d ≤ V.sum+1))))
    (_incl : d ∈ Q) (limit : ∀ c ∈ Q, c ≤ d)
    (id : Identifies l H V (tests l P Q)) (cost : h.sum+v.sum = H.sum+V.sum)
    (ah : Pos h) (_av : Pos v)
    (matchAll : ∀ i ∈ tests k P Q, offset k h v i = offset k H V i) :
    v.sum ≤ V.sum := by
  apply Nat.le_of_not_gt
  intro more
  obtain ⟨t, pt, _, save, same⟩ := ReadingExtension.strip_early strip fit ph small cost ah more
    (fun i m => matchAll i (List.mem_append_left _ m))
  obtain ⟨p, last, maximal⟩ := ReadingExtension.last P
  have early : p < H.sum := by
    rcases last with rfl | mem
    · omega
    · obtain ⟨a, ma, lt⟩ := small p mem
      exact Nat.lt_of_lt_of_le lt (cost_le ma)
  obtain ⟨u, pu, less, lossless, shift⟩ := witness ph pt save same small last maximal early
  have room := capacity fitL high dT early shift
  obtain ⟨w, pw, sum, bounded, matchW⟩ := extend pv cap shape room
  have budget : u.sum+w.sum = H.sum+V.sum := by omega
  have agree := ReadingExtension.match_tests fitL (Nat.le_of_lt early) maximal
    (fun c mc => Nat.le_trans (limit c mc) dT) budget (by omega) lossless bounded
    (fun c mc => matchW c (limit c mc))
  have := (id.2 u w budget pu pw agree).2.sum_nat
  omega

end PrimeGeometry.Squares.ReadingReverse
