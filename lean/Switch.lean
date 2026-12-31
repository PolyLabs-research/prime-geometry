import Examples

/-!
# Changing which pair contains 5

The words describe the same sum. One upper choice changes
its encoding, from 1 in (3,5) to 0 in (5,7). The budget drops by one.
Here we prove the exact least periods for all m ≥ 1, with 2m+1 choices.
-/

namespace PrimeGeometry.Switch

open PrimeGeometry.Examples

def lowHigh : Nat → Word
  | 0 => []
  | m + 1 => false :: true :: lowHigh m

def highLow : Nat → Word
  | 0 => []
  | m + 1 => true :: false :: highLow m

theorem weights (m : Nat) :
    (lowHigh m).count true = m ∧ (highLow m).count true = m := by
  induction m with
  | zero => decide
  | succ m ih => simp [lowHigh, highLow, ih.1, ih.2]

theorem alternates (m : Nat) :
    sweep 1 (lowHigh m) = highLow m ∧ sweep 0 (highLow m) = lowHigh m := by
  induction m with
  | zero => decide
  | succ m ih => simp [lowHigh, highLow, sweep, ih.1, ih.2]

theorem before (m : Nat) :
    turn (m + 1) (true :: lowHigh m) = false :: highLow m ∧
    turn (m + 1) (false :: highLow m) = true :: lowHigh m := by
  simp [turn, (weights m).1, (weights m).2, sweep, (alternates m).1, (alternates m).2]

/-- The marked ring has ones at positive even indices in a period of length 2m+2. -/
def ring (m i : Nat) : Bool := decide (i % 2 = 0 ∧ i % (2 * m + 2) ≠ 0)

theorem periodic (m i : Nat) : ring m (i + (2 * m + 2)) = ring m i := by
  unfold ring
  rw [Nat.add_mod_right, show (i + (2 * m + 2)) % 2 = i % 2 by omega]

theorem isolated (m i : Nat) (h : ring m i = true) : ring m (i + 1) = false := by
  simp [ring] at h ⊢
  omega

/-- Consecutive 01 blocks, stopping before the wrap. -/
theorem interior (m j r : Nat) (bound : j + r ≤ m) :
    window (ring m) (2 * j + 1) (2 * r) = lowHigh r := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    have lo : ring m (2 * j + 1) = false := by simp [ring]
    have hi : ring m (2 * j + 1 + 1) = true := by
      unfold ring
      rw [Nat.mod_eq_of_lt (show 2 * j + 1 + 1 < 2 * m + 2 by omega)]
      simp
      omega
    rw [Nat.mul_succ, window, window, lo, hi, lowHigh]
    rw [show 2 * j + 1 + 1 + 1 = 2 * (j + 1) + 1 by omega, ih (j + 1) (by omega)]

theorem start (m : Nat) :
    window (ring m) 0 (2 * m + 1) = false :: lowHigh m := by
  rw [window]
  have first : ring m 0 = false := by simp [ring]
  rw [first, interior m 0 m (by omega)]

theorem full_weight (m i : Nat) :
    (window (ring m) i (2 * m + 2)).count true = m := by
  induction i with
  | zero =>
    have last : ring m (2 * m + 1) = false := by simp [ring]
    rw [window_split (ring m) 0 (2*m+1) 1, start]
    simp [window, last, (weights m).1]
  | succ i ih =>
    rw [window] at ih
    rw [window_split (ring m) (i+1) (2*m+1) 1]
    rw [show i + 1 + (2 * m + 1) = i + (2 * m + 2) by omega]
    simp [window, periodic, List.count_cons] at ih ⊢
    omega

theorem wrap (m i n : Nat) :
    window (ring m) (i + (2 * m + 2)) n = window (ring m) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [window, window, periodic,
        show i + (2 * m + 2) + 1 = i + 1 + (2 * m + 2) by omega, ih]

/-- Each application of the actual turn function moves an n-window back one. -/
theorem move (m i k : Nat) :
    after m k (window (ring m) (i + k) (2 * m + 1)) =
      window (ring m) i (2 * m + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [after, ← Nat.add_assoc]
    have weight := full_weight m (i+k)
    rw [show 2*m+2 = 1+(2*m+1) by omega] at weight
    rw [turn_isolated _ (isolated m) _ _ _ weight]
    exact ih

/-- The window at zero differs from every other offset in one circuit.
    An even offset differs at bit zero and an odd one at bit two. -/
theorem different (m : Nat) (hm : 0 < m) (i : Nat) (hi : 0 < i) (lt : i < 2 * m + 2) :
    window (ring m) i (2*m+1) ≠ window (ring m) 0 (2*m+1) := by
  intro e
  rw [show 2*m+1 = (2*m-2) + 1 + 1 + 1 by omega] at e
  simp only [window, List.cons.injEq] at e
  have h0 := e.1
  have h2 := e.2.2.1
  have a : ring m 0 = false := by simp [ring]
  have b : ring m (0+1+1) = true := by
    unfold ring
    rw [Nat.mod_eq_of_lt (show 0+1+1 < 2*m+2 by omega)]
    decide
  rw [a] at h0
  rw [b] at h2
  unfold ring at h0 h2
  rw [Nat.mod_eq_of_lt lt] at h0
  simp at h0 h2
  omega

theorem commute (b i k : Nat) (w : Word) :
    after b i (after b k w) = after b k (after b i w) := by
  have add : ∀ (s t : Nat) (v : Word),
      after b s (after b t v) = after b (s + t) v := by
    intro s t
    induction t with
    | zero => intro v; rfl
    | succ t ih => intro v; rw [after, ih, Nat.add_succ]; rfl
  rw [add, add, Nat.add_comm]

def Least (b k : Nat) (w : Word) : Prop :=
  0 < k ∧ after b k w = w ∧ ∀ t, 0 < t → t < k → after b t w ≠ w

/-- Every phase of the ring after deleting one alternating mark has full period. -/
theorem full_period (m : Nat) (hm : 0 < m) (i : Nat) :
    Least m (2*m+2) (window (ring m) i (2*m+1)) := by
  refine ⟨by omega, ?_, ?_⟩
  · have e := move m i (2*m+2)
    rw [wrap] at e
    exact e
  · intro t ht ht' h
    have toZero := move m 0 i
    rw [Nat.zero_add] at toZero
    have eq := congrArg (after m i) h
    rw [commute, toZero] at eq
    have back := move m (2*m+2-t) t
    rw [Nat.sub_add_cancel (by omega : t ≤ 2*m+2)] at back
    have full := wrap m 0 (2*m+1)
    rw [Nat.zero_add] at full
    rw [full, eq] at back
    exact different m hm (2*m+2-t) (by omega) (by omega) back.symm

/-- Switching the first pair from (3,5) to (5,7) while retaining 5. -/
theorem switch_periods (m : Nat) (hm : 0 < m) :
    Least (m+1) 2 (true :: lowHigh m) ∧
    Least m (2*m+2) (false :: lowHigh m) := by
  constructor
  · obtain ⟨h0, h1⟩ := before m
    refine ⟨by decide, ?_, ?_⟩
    · simp [after, h0, h1]
    · intro t ht lt
      rw [show t = 1 by omega]
      simp [after, h0]
  · rw [← start]
    exact full_period m hm 0

theorem window_len (w : Nat → Bool) (i n : Nat) : (window w i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [window, ih]

theorem window_bit (w : Nat → Bool) (i n j : Nat) (h : j < (window w i n).length) :
    (window w i n)[j] = w (i + j) := by
  induction n generalizing i j with
  | zero => simp [window] at h
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [window, List.getElem_cons_succ]
      rw [ih, show i + 1 + j = i + (j + 1) by omega]

theorem old_len (m : Nat) : (true :: lowHigh m).length = 2*m + 1 := by
  have h := congrArg List.length (start m)
  rw [window_len, List.length_cons] at h
  exact h.symm

theorem old_bit (m j : Nat) (h : j < (true :: lowHigh m).length) :
    (true :: lowHigh m)[j] = decide (j % 2 = 0) := by
  cases j with
  | zero => rfl
  | succ j =>
    have bound := h
    rw [old_len] at bound
    have hi : lowHigh m = window (ring m) 1 (2*m) := (interior m 0 m (by omega)).symm
    simp only [hi, List.getElem_cons_succ]
    rw [window_bit, ring, Nat.mod_eq_of_lt (show 1+j < 2*m+2 by omega)]
    simp [Nat.add_comm 1 j]

/-- A visible upper choice has even index s, counting the first place as 0.
    Clearing it rotates the ring so that its missing mark is at s. -/
theorem delete_mark (m s : Nat) (hs : s ≤ 2*m) (even : s % 2 = 0) :
    (true :: lowHigh m).set s false =
      window (ring m) (2*m+2-s) (2*m+1) := by
  apply List.ext_getElem (by rw [List.length_set, old_len, window_len])
  intro j h h'
  have bound := h'
  rw [window_len] at bound
  rw [List.getElem_set, old_bit, window_bit, ring]
  have parity : (2*m+2-s+j) % 2 = j % 2 := by omega
  rw [parity]
  by_cases same : s = j
  · rw [ite_eq_left same, show 2*m+2-s+j = 2*m+2 by omega]
    simp
  · rw [ite_eq_right same]
    have ne : (2*m+2-s+j) % (2*m+2) ≠ 0 := by
      by_cases lt : j < s
      · rw [Nat.mod_eq_of_lt (by omega : 2*m+2-s+j < 2*m+2)]
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : 2*m+2-s+j ≥ 2*m+2),
            Nat.mod_eq_of_lt (by omega : 2*m+2-s+j-(2*m+2) < 2*m+2)]
        omega
    simp [ne]

/-- Any upper position works. The period is least in both encodings. -/
theorem switch_any_upper (m s : Nat) (hm : 0 < m) (hs : s ≤ 2*m) (even : s % 2 = 0) :
    Least (m+1) 2 (true :: lowHigh m) ∧
    Least m (2*m+2) ((true :: lowHigh m).set s false) := by
  rw [delete_mark m s hs even]
  exact ⟨(switch_periods m hm).1, full_period m hm _⟩

/-- Translate each choice to the lower or upper member of the pair. -/
def selected (lows : List Nat) (word : Word) : List Nat :=
  lows.zipWith (fun p high => p + 2 * high.toNat) word

/-- The example uses identical summands. The supply available at the
    all-low word is three in the first system and two in the second. -/
theorem same_sum_161 :
    let a := [3, 11, 29, 41, 71]
    let b := [5, 11, 29, 41, 71]
    let primes := [5, 11, 31, 41, 73]
    let x := true :: lowHigh 2
    let y := false :: lowHigh 2
    selected a x = primes ∧ selected b y = primes ∧ primes.sum = 161 ∧
    a.sum + 2 * 3 = 161 ∧ b.sum + 2 * 2 = 161 ∧
    x.count true = 3 ∧ y.count true = 2 ∧
    Least 3 2 x ∧ Least 2 6 y := by
  dsimp only
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    switch_periods 2 (by decide)⟩

end PrimeGeometry.Switch
