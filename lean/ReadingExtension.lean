import ReadingChange

/-!
# Rivals with more repeat cost at a taller height

Suppose the last early position is p and the first late cap is d.
The rival repeats may be shortened independently, keeping their values
at every cap up to d and fitting all of them under k−p. Their possible
totals fill an integer interval. This avoids any assumptions about the
multiplicity of the largest repeat or the choice of repeat windows.
-/

namespace PrimeGeometry.Squares.ReadingExtension

open ReadingWindows (capped)
open ReadingChange ReadingSharp

variable {k l p d n : Nat} {H V h v P Q : List Nat}

private theorem cap_cons (j x : Nat) (xs : List Nat) :
    capped j (x::xs) = min j x + capped j xs := by
  simp [capped]

private theorem cap_mono (v : List Nat) {i j : Nat} (le : i ≤ j) :
    capped i v ≤ capped j v := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons x v ih => rw [cap_cons, cap_cons]; omega

/-- Every integer between the two capped sums is attainable by trimming
    the entries, without changing any capped sum at or below d. -/
theorem trim {b : Nat} (pos : ∀ x ∈ v, 0 < x) (le : d ≤ b)
    (lo : capped d v ≤ n) (hi : n ≤ capped b v) :
    ∃ w : List Nat, w.sum = n ∧ (∀ x ∈ w, 0 < x) ∧ (∀ x ∈ w, x ≤ b) ∧
      ∀ j ≤ d, capped j w = capped j v := by
  induction v generalizing n with
  | nil =>
    have : n = 0 := Nat.eq_zero_of_le_zero hi
    exact ⟨[], by simp [this]⟩
  | cons x v ih =>
    rw [cap_cons] at lo hi
    rw [List.forall_mem_cons] at pos
    let a := min (min b x) (n - capped d v)
    have step := cap_mono v le
    have ha : min d x ≤ a := by unfold a; omega
    have ub : a ≤ min b x := Nat.min_le_left _ _
    have hab : a ≤ n - capped d v := Nat.min_le_right _ _
    obtain ⟨w, sum, pw, bound, agree⟩ := ih (n := n-a) pos.2 (by omega)
      (by unfold a; omega)
    by_cases zero : a = 0
    · refine ⟨w, by omega, pw, bound, ?_⟩
      intro j hj
      rw [cap_cons, agree j hj]; omega
    refine ⟨a::w, ?_, ?_, ?_, ?_⟩
    · rw [List.sum_cons, sum]; omega
    · rw [List.forall_mem_cons]; exact ⟨by omega, pw⟩
    · rw [List.forall_mem_cons]; exact ⟨by omega, bound⟩
    · intro j hj
      rw [cap_cons, cap_cons, agree j hj]; omega

private theorem cap_le (v : List Nat) (j : Nat) : capped j v ≤ v.sum := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons x v ih => rw [cap_cons, List.sum_cons]; omega

theorem full {j : Nat} (ok : ∀ x ∈ v, x ≤ j) : capped j v = v.sum := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [List.forall_mem_cons] at ok
    rw [cap_cons, List.sum_cons, ih ok.2]; omega

private theorem correction {i : Nat} (fit : h.sum + v.sum ≤ k) (hi : i ≤ k) :
    offset k h v i + i^2 = k^2 + 2*capped (k-i) v + upper i h := by
  have z : 2*capped (k-i) v + lower k i v = 2*v.sum := by
    clear fit
    induction v with
    | nil => rfl
    | cons x v ih => rw [cap_cons, lower, List.sum_cons]; omega
  have := offset_identity fit hi
  omega

private theorem quiet {i : Nat} (fit : h.sum ≤ i) : upper i h = 0 := by
  exact (upper_zero i h).mpr (fun x m => Nat.le_trans (cost_le m) fit)

theorem late_iff {j : Nat} (fit : H.sum+V.sum ≤ k) (cost : h.sum+v.sum = H.sum+V.sum)
    (le : V.sum ≤ v.sum) (lo : j ≤ V.sum) :
    offset k h v (k-j) = offset k H V (k-j) ↔ capped j v = capped j V := by
  have one := correction (i := k-j) fit (by omega)
  have two := correction (i := k-j) (k := k) (h := h) (v := v) (by omega) (by omega)
  rw [quiet (h := H) (by omega), show k-(k-j) = j by omega] at one
  rw [quiet (h := h) (by omega), show k-(k-j) = j by omega] at two
  omega

private theorem upper_bound {i : Nat} (fit : H.sum+V.sum ≤ k)
    (cost : h.sum+v.sum = H.sum+V.sum) (early : i ≤ H.sum)
    (eq : offset k h v i = offset k H V i) :
    upper i h + 2*capped (k-i) v = upper i H + 2*V.sum := by
  have one := correction (i := i) fit (by omega)
  have two := correction (i := i) (k := k) (h := h) (v := v) (by omega) (by omega)
  have z : capped (k-i) V = V.sum := full (fun _ m => by have := cost_le m; omega)
  omega

private theorem clipped {i : Nat} (fit : h.sum+v.sum ≤ k) (drop : capped (k-i) v < v.sum) :
    upper i h = 0 := by
  by_cases le : h.sum ≤ i
  · exact quiet le
  have z : capped (k-i) v = v.sum := full (fun _ m => by have := cost_le m; omega)
  omega

theorem last (P : List Nat) :
    ∃ p, (p = 0 ∨ p ∈ P) ∧ ∀ i ∈ P, i ≤ p := by
  cases eq : P.max? with
  | none => exact ⟨0, Or.inl rfl, by simp [List.max?_eq_none_iff.mp eq]⟩
  | some p =>
    obtain ⟨mem, bound⟩ := List.max?_eq_some_iff.mp eq
    exact ⟨p, Or.inr mem, bound⟩

/-- The lossless raise witness leaves a repeat total no larger than
    the original rival's capped mass at the last early position. -/
theorem room {t : List Nat} (fit : H.sum+V.sum ≤ k)
    (cost : h.sum+v.sum = H.sum+V.sum) (grow : h.sum ≤ t.sum)
    (small : ∀ i ∈ P, i ≤ H.sum)
    (early : ∀ i ∈ P, offset k h v i = offset k H V i)
    (atEnd : p = 0 ∨ p ∈ P) (matchT : Lossless H P t) :
    H.sum + V.sum - t.sum ≤ capped (k-p) v := by
  by_cases clippedAt : capped (k-p) v < v.sum
  · have mem : p ∈ P := by
      rcases atEnd with rfl | mem
      · have z : capped (k-0) v = v.sum := full (fun _ m => by have := cost_le m; omega)
        omega
      · exact mem
    have zero := clipped (h := h) (by omega) clippedAt
    have eq := upper_bound fit cost (small p mem) (early p mem)
    have lossless := matchT p mem
    omega
  · omega

/-- Isolate the lossless raise list, independent of the late caps. -/
theorem strip_early (strip : Strip) (fit : H.sum+V.sum ≤ k)
    (ph : Pos H) (small : ∀ i ∈ P, ∃ a ∈ H, i < a)
    (cost : h.sum+v.sum = H.sum+V.sum) (ah : Pos h) (more : V.sum < v.sum)
    (early : ∀ i ∈ P, offset k h v i = offset k H V i) :
    ∃ t : List Nat, Pos t ∧ h.sum ≤ t.sum ∧ t.sum < H.sum ∧ Lossless H P t := by
  have high (i : Nat) (m : i ∈ P) : i ≤ H.sum := by
    obtain ⟨a, ma, lt⟩ := small i m
    exact Nat.le_trans (Nat.le_of_lt lt) (cost_le ma)
  let f (i : Nat) := v.sum - capped (k-i) v
  have start : f 0 = 0 := by
    have z : capped (k-0) v = v.sum := full (fun _ m => by have := cost_le m; omega)
    unfold f; omega
  have mono : ∀ i ∈ P, ∀ j ∈ P, i ≤ j → f i ≤ f j := by
    intro i _ j _ le
    have := cap_mono v (i := k-j) (j := k-i) (by omega)
    unfold f; omega
  have quietAt : ∀ i ∈ P, 0 < f i → upper i h = 0 := by
    intro i _ lt
    exact clipped (k := k) (v := v) (by omega) (by unfold f at lt; omega)
  have same : ∀ i ∈ P, 2*H.sum + upper i h = upper i H + 2*h.sum + 2*f i := by
    intro i m
    have eq := upper_bound fit cost (high i m) (early i m)
    have := cap_le v (k-i)
    unfold f; omega
  exact strip H P h f ph ah small (by omega) start mono quietAt same

/-- Combine a lossless raise witness with any repeat list that fits at
    the final early position and reproduces the late capped sums. -/
theorem match_tests {t w : List Nat} (fit : H.sum+V.sum ≤ l)
    (hp : p ≤ H.sum) (maximal : ∀ i ∈ P, i ≤ p)
    (limit : ∀ c ∈ Q, c ≤ V.sum) (budget : t.sum + w.sum = H.sum + V.sum)
    (more : V.sum ≤ w.sum) (matchT : Lossless H P t) (bounded : ∀ x ∈ w, x ≤ l-p)
    (matchW : ∀ c ∈ Q, capped c w = capped c V) :
    ∀ i ∈ tests l P Q, offset l t w i = offset l H V i := by
  intro i mi
  rcases List.mem_append.mp mi with m | m
  · have ip := maximal i m
    have z : capped (l-i) w = w.sum := full (fun x mx => by have := bounded x mx; omega)
    have u : capped (l-i) V = V.sum := full (fun x mx => by have := cost_le mx; omega)
    have eq := matchT i m
    have a := correction (h := t) (v := w) (i := i) (k := l) (by omega) (by omega)
    have b := correction (h := H) (v := V) (i := i) (k := l) (by omega) (by omega)
    omega
  · obtain ⟨c, mc, rfl⟩ := List.mem_map.mp m
    exact (late_iff fit budget more (limit c mc)).mpr (matchW c mc)

/-- An increased repeat total matching all the tests at k can also
    match the corresponding tests at l. The rival lists may change. -/
theorem transport (strip : Strip) (fit : H.sum+V.sum ≤ k) (kl : k ≤ l)
    (ph : Pos H) (small : ∀ i ∈ P, ∃ a ∈ H, i < a)
    (cap : ∀ d' ∈ V, d' ≤ d) (dT : d ≤ V.sum)
    (incl : d ∈ Q) (limit : ∀ c ∈ Q, c ≤ d)
    (cost : h.sum+v.sum = H.sum+V.sum) (ah : Pos h) (av : Pos v)
    (more : V.sum < v.sum)
    (matchAll : ∀ i ∈ tests k P Q, offset k h v i = offset k H V i) :
    ∃ t w : List Nat, t.sum + w.sum = H.sum + V.sum ∧ Pos t ∧ Pos w ∧ V.sum < w.sum ∧
      ∀ i ∈ tests l P Q, offset l t w i = offset l H V i := by
  have early (i : Nat) (m : i ∈ P) : offset k h v i = offset k H V i :=
    matchAll i (List.mem_append_left _ m)
  have high (i : Nat) (m : i ∈ P) : i ≤ H.sum := by
    obtain ⟨a, ma, lt⟩ := small i m
    exact Nat.le_trans (Nat.le_of_lt lt) (cost_le ma)
  have late (c : Nat) (m : c ∈ Q) : capped c v = capped c V := by
    apply (late_iff fit cost (Nat.le_of_lt more) (Nat.le_trans (limit c m) dT)).mp
    exact matchAll _ (List.mem_append_right _ (List.mem_map_of_mem m))
  have atD : capped d v = V.sum := (late d incl).trans (full cap)
  obtain ⟨t, pt, grow, less, matchT⟩ := strip_early strip fit ph small cost ah more early
  obtain ⟨p, atEnd, maximal⟩ := last P
  have hp : p ≤ H.sum := atEnd.elim (fun e => by omega) (high p)
  have enough := room fit cost grow high early atEnd matchT
  obtain ⟨w, sw, pw, bounded, matchW⟩ := trim (d := d) av (by omega) (by omega) enough
  have budget : t.sum + w.sum = H.sum + V.sum := by omega
  refine ⟨t, w, budget, pt, pw, by omega, ?_⟩
  exact match_tests (by omega) hp maximal (fun c mc => Nat.le_trans (limit c mc) dT)
    budget (by omega) matchT (fun x mx => by have := bounded x mx; omega)
    (fun c mc => (matchW c (limit c mc)).trans (late c mc))

/-- Hence identification at the taller height rules out excess repeat
    mass at the shorter height. The empty repeat list uses d = 0. -/
theorem bound (strip : Strip) (fit : H.sum+V.sum ≤ k) (kl : k ≤ l)
    (ph : Pos H) (_pv : Pos V) (small : ∀ i ∈ P, ∃ a ∈ H, i < a)
    (cap : ∀ d' ∈ V, d' ≤ d) (dT : d ≤ V.sum)
    (incl : d ∈ Q) (limit : ∀ c ∈ Q, c ≤ d)
    (id : Identifies l H V (tests l P Q)) (cost : h.sum+v.sum = H.sum+V.sum)
    (ah : Pos h) (av : Pos v)
    (matchAll : ∀ i ∈ tests k P Q, offset k h v i = offset k H V i) :
    v.sum ≤ V.sum := by
  apply Nat.le_of_not_gt
  intro more
  obtain ⟨t, w, budget, pt, pw, extra, agree⟩ :=
    transport strip fit kl ph small cap dT incl limit cost ah av more matchAll
  have := (id.2 t w budget pt pw agree).2.sum_nat
  omega

end PrimeGeometry.Squares.ReadingExtension
