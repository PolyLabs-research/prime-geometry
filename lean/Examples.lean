import Std

/-!
# Short returns for the disjoint prime pairs

Read a word from left to right in visit order. A low choice is `false` (0),
a high choice is `true` (1). At 161 and 163 the pairs are (11,13), (17,19),
(29,31), (41,43), (59,61). Their lower members sum to 157, so the budgets
are (161 − 157) / 2 = 2 and (163 − 157) / 2 = 3.

The general lemmas below justify the enumeration. The final theorems
compute particular examples in Lean's kernel.
-/

namespace PrimeGeometry.Examples

abbrev Word := List Bool

/-- Spend or release a two, then pass the updated supply to the next visit. -/
def sweep : Nat → Word → Word
  | _, [] => []
  | f, true :: xs => false :: sweep (f + 1) xs
  | 0, false :: xs => false :: sweep 0 xs
  | f + 1, false :: xs => true :: sweep f xs

def turn (b : Nat) (w : Word) : Word :=
  sweep (b - w.count true) w

/-- After a sweep, the number of high choices is within the initial budget. -/
theorem sweep_bound (f : Nat) (w : Word) :
    (sweep f w).count true ≤ f + w.count true := by
  induction w generalizing f with
  | nil => simp [sweep]
  | cons x xs ih =>
    cases x
    · cases f with
      | zero => simpa [sweep, List.count_cons] using ih 0
      | succ f =>
        have h := ih f
        simp [sweep]
        omega
    · have h := ih (f + 1)
      simp [sweep]
      omega

theorem sweep_length (f : Nat) (w : Word) :
    (sweep f w).length = w.length := by
  induction w generalizing f with
  | nil => rfl
  | cons x xs ih => cases x <;> cases f <;> simp [sweep, ih]

/-- At each new position choose 0 or 1, in that order. -/
def words : Nat → List Word
  | 0 => [[]]
  | n + 1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem mem_words (n : Nat) (w : Word) :
    w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons x xs => cases x <;> simp [words, ih]

/-- Each prefix is injective, and the two prefix families are disjoint. -/
theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map _ (by simp) ih
    · exact List.Pairwise.map _ (by simp) ih
    · simp

def starts (n b : Nat) : List Word :=
  (words n).filter (fun w => w.count true ≤ b)

theorem mem_starts (n b : Nat) (w : Word) :
    w ∈ starts n b ↔ w.length = n ∧ w.count true ≤ b := by
  simp [starts, mem_words]

theorem starts_nodup (n b : Nat) : (starts n b).Nodup :=
  List.Pairwise.filter _ (words_nodup n)

theorem turn_legal (n b : Nat) (w : Word) (hw : w ∈ starts n b) :
    turn b w ∈ starts n b := by
  obtain ⟨hLen, hBound⟩ := (mem_starts n b w).mp hw
  apply (mem_starts n b _).mpr
  refine ⟨(sweep_length _ _).trans hLen, ?_⟩
  unfold turn
  have h := sweep_bound (b - w.count true) w
  omega

/- A turn on a visible window of a ring. At position i the first d bits
   are hidden, so their ones give the free supply. The visible bit at i+d
   is visited, producing the bit at i. Indices of w continue around the ring.
   The proof works for any stream with these local properties. -/

def window (w : Nat → Bool) (i : Nat) : Nat → Word
  | 0 => []
  | n + 1 => w i :: window w (i + 1) n

theorem window_split (w : Nat → Bool) (i d n : Nat) :
    window w i (d + n) = window w i d ++ window w (i + d) n := by
  induction d generalizing i with
  | zero => simp [window]
  | succ d ih =>
    rw [Nat.succ_add, window, ih, window, List.cons_append]
    rw [show i + 1 + d = i + (d + 1) by omega]

/-- The local hypotheses say how much is available after each visit
    and when it is possible to append a one. -/
theorem sweep_window (w : Nat → Bool) (d : Nat) (f : Nat → Nat)
    (balance : ∀ i, f (i + 1) + (w i).toNat = f i + (w (i + d)).toNat)
    (canRaise : ∀ i, w i = true ↔ w (i + d) = false ∧ 0 < f i)
    (i n : Nat) :
    sweep (f i) (window w (i + d) n) = window w i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [window, window, show i + d + 1 = i + 1 + d by omega]
    have h := balance i
    have t := canRaise i
    cases hi : w i <;> cases hv : w (i + d) <;>
      simp [hi, hv] at h t
    · rw [show f i = 0 by omega, sweep, ← ih (i + 1), show f (i + 1) = 0 by omega]
    · rw [sweep, ← ih (i + 1), show f (i + 1) = f i + 1 by omega]
    · rw [show f i = f (i + 1) + 1 by omega, sweep, ih]

/-- The n+1 ring, with no neighbouring ones (including the join). -/
theorem turn_isolated (w : Nat → Bool)
    (isolated : ∀ t, w t = true → w (t + 1) = false)
    (i n b : Nat) (weight : (window w i (1 + n)).count true = b) :
    turn b (window w (i + 1) n) = window w i n := by
  rw [window_split w i 1 n, List.count_append] at weight
  have free : b - (window w (i + 1) n).count true = (w i).toNat := by
    cases h : w i <;> simp [window, h] at weight ⊢ <;> omega
  unfold turn
  rw [free]
  apply sweep_window w 1 (fun t => (w t).toNat)
  · intro t
    exact Nat.add_comm _ _
  · intro t
    cases h : w t
    · simp
    · simp [isolated t h]

/-- The n+2 ring. Two ones cannot occur two places apart, and each
    one has an adjacent one. Both conditions hold for 11 followed by n zeros
    repeated cyclically, with n ≥ 2. -/
theorem turn_adjacent (w : Nat → Bool)
    (apart : ∀ t, w t = true → w (t + 2) = false)
    (paired : ∀ t, w (t + 1) = true → w t = true ∨ w (t + 2) = true)
    (i n b : Nat) (weight : (window w i (2 + n)).count true = b) :
    turn b (window w (i + 2) n) = window w i n := by
  rw [window_split w i 2 n, List.count_append] at weight
  let f := fun t => (w t).toNat + (w (t + 1)).toNat
  have free : b - (window w (i + 2) n).count true = f i := by
    cases h : w i <;> cases h' : w (i + 1) <;>
      simp [window, h, h', f] at weight ⊢ <;> omega
  unfold turn
  rw [free]
  apply sweep_window w 2 f
  · intro t
    unfold f
    rw [show t + 1 + 1 = t + 2 by omega]
    omega
  · intro t
    have h := apart t
    have j := paired t
    cases ht : w t <;> cases ht' : w (t + 1) <;> cases ht'' : w (t + 2) <;>
      simp [f, ht, ht', ht''] at h j ⊢

def after (b : Nat) : Nat → Word → Word
  | 0, w => w
  | k + 1, w => after b k (turn b w)

/-- Return after k turns, allowing an earlier return. -/
def returning (n b k : Nat) : List Word :=
  (starts n b).filter (fun w => after b k w == w)

theorem mem_returning (n b k : Nat) (w : Word) :
    w ∈ returning n b k ↔
      (w.length = n ∧ w.count true ≤ b) ∧ after b k w = w := by
  simp [returning, mem_starts]

theorem returning_nodup (n b k : Nat) : (returning n b k).Nodup :=
  List.Pairwise.filter _ (starts_nodup n b)

def w00100 : Word := [false, false, true, false, false]
def w10010 : Word := [true, false, false, true, false]
def w01001 : Word := [false, true, false, false, true]
def w01010 : Word := [false, true, false, true, false]
def w10101 : Word := [true, false, true, false, true]

/-- The orbit order at 161 is 00100 → 10010 → 01001 → 00100. -/
theorem cycle_161 :
    turn 2 w00100 = w10010 ∧ turn 2 w10010 = w01001 ∧ turn 2 w01001 = w00100 := by
  decide

/-- Returning words are listed in lexicographic order. -/
theorem returns_161 :
    (starts 5 2).length = 16 ∧ returning 5 2 1 = [] ∧ returning 5 2 2 = [] ∧
    returning 5 2 3 = [w00100, w01001, w10010] := by
  decide

theorem cycle_163 :
    turn 3 w01010 = w10101 ∧ turn 3 w10101 = w01010 := by
  decide

theorem returns_163 :
    (starts 5 3).length = 26 ∧ returning 5 3 1 = [] ∧
    returning 5 3 2 = [w01010, w10101] ∧ returning 5 3 3 = [] := by
  decide

theorem no_short_return_7_3 :
    (starts 7 3).length = 64 ∧ returning 7 3 1 = [] ∧ returning 7 3 2 = [] ∧
    returning 7 3 3 = [] ∧ returning 7 3 4 = [] := by
  decide

/-- Each list starts at a chosen representative and follows whole turns at 161. -/
def cycles161 : List (List Word) :=
  [ [w00100, w10010, w01001],
    [ [false, true, false, false, false],  -- 01000
      [true, false, true, false, false],  -- 10100
      w01010,
      [false, false, true, false, true],  -- 00101
      [false, false, false, true, false],  -- 00010
      [true, false, false, false, true] ],  -- 10001
    [ [false, false, false, false, false], -- 00000
      [true, true, false, false, false],  -- 11000
      [false, false, true, true, false],  -- 00110
      [false, false, false, false, true], -- 00001
      [true, false, false, false, false], -- 10000
      [false, true, true, false, false],  -- 01100
      [false, false, false, true, true] ] ] -- 00011

/--
A turn sends each list to its left rotation, including the wrap back to
its first entry. Across the three lists no word repeats, so each length
is the exact period. The two membership checks prove both legal inclusion
and exhaustive coverage.
-/
theorem cycle_lengths_161 :
    cycles161.map List.length = [3, 6, 7] ∧
    (∀ orbit ∈ cycles161, orbit.map (turn 2) = orbit.drop 1 ++ orbit.take 1) ∧
    cycles161.flatten.Nodup ∧
    (∀ w ∈ cycles161.flatten, w ∈ starts 5 2) ∧
    (∀ w ∈ starts 5 2, w ∈ cycles161.flatten) := by
  decide

/-- The earliest positive return at (7,3) is 8, attained by 0101000. -/
theorem first_return_7_3 :
    (∀ k : Nat, 0 < k → k < 8 → returning 7 3 k = []) ∧
    [false, true, false, true, false, false, false] ∈ returning 7 3 8 := by
  constructor
  · have all : ∀ k ∈ [1, 2, 3, 4, 5, 6, 7], returning 7 3 k = [] := by decide
    intro k hk h8
    apply all
    simp
    omega
  · decide

end PrimeGeometry.Examples
