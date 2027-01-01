import ReadingRectangle

/-!
# Combining raise counts

A block of raises with a known total odd weight admits an interval of
counts in steps of two. Such intervals add without gaps in that parity.
At a known allocation another allocation is possible exactly when two
distinct blocks have room to exchange a step.
-/

namespace PrimeGeometry.Squares.ReadingCounts

open ReadingRectangle

def weight (xs : List Nat) := (xs.map (fun x => 2*x-1)).sum

/-- The block between two consecutive cuts a and b. -/
def Block (a b w n : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ weight xs = w ∧ ∀ x ∈ xs, a < x ∧ x ≤ b

variable {a b w n : Nat} {xs : List Nat}

theorem weight_sum (bound : ∀ x ∈ xs, a < x ∧ x ≤ b) :
    weight xs + xs.length = 2*xs.sum := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at bound
    have := ih bound.2
    simp only [weight, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    omega

theorem block_iff :
    Block a b w n xs ↔ n % 2 = w % 2 ∧ Realises n (a+1) b ((w+n)/2) xs := by
  constructor
  · rintro ⟨len, wt, bound⟩
    have := weight_sum bound
    exact ⟨by omega, len, by omega, bound⟩
  · rintro ⟨par, len, total, bound⟩
    have := weight_sum (a:=a) bound
    exact ⟨len, by omega, bound⟩

/-- The raw ceiling and floor, before selecting the required parity. -/
theorem counts_iff (ab : a < b) :
    (∃ xs, Block a b w n xs) ↔
      (w + 2*b - 2)/(2*b-1) ≤ n ∧ n ≤ w/(2*a+1) ∧ n % 2 = w % 2 := by
  have hi : n*(2*b-1)+n = 2*(n*b) := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm]
    have : n ≤ n*b := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have lo : n*(2*a+1)+n = 2*(n*(a+1)) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.mul_add, Nat.mul_one]
    omega
  simp only [block_iff, exists_and_left, exists_iff,
    Nat.div_le_iff_le_mul (show 0 < 2*b-1 by omega),
    Nat.le_div_iff_mul_le (show 0 < 2*a+1 by omega)]
  omega

/-- Round a ceiling up and a floor down to the parity of the weight. -/
def low (aCeil w : Nat) := aCeil + (w+aCeil)%2
def high (aFloor w : Nat) := aFloor - (w+aFloor)%2

theorem rounded_counts_iff (ab : a < b) :
    (∃ xs, Block a b w n xs) ↔
      low ((w + 2*b - 2)/(2*b-1)) w ≤ n ∧
      n ≤ high (w/(2*a+1)) w ∧ n % 2 = w % 2 := by
  rw [counts_iff ab]
  unfold low high
  have : 0 ≤ w/(2*a+1) := Nat.zero_le _
  omega

/-- A known feasible count gives the same local rigidity test as the rectangle. -/
theorem rigid_iff (p : Block a b w n xs) :
    (∀ ys, Block a b w n ys → ys.Perm xs) ↔
      margin n (a+1) b ((w+n)/2) ≤ 1 := by
  obtain ⟨par, real⟩ := block_iff.mp p
  obtain ⟨l, h⟩ := bounds real
  rw [← unique_of_feasible l h]
  constructor
  · exact fun f => ⟨xs, real, fun ys ok => f ys (block_iff.mpr ⟨par, ok⟩)⟩
  · rintro ⟨zs, _, un⟩ ys py
    exact (un ys (block_iff.mp py).2).trans (un xs real).symm

/-- One interval, with its known count n and both endpoints inclusive. -/
structure Choice where
  lo : Nat
  n : Nat
  hi : Nat

def Choice.Allows (q : Choice) (x : Nat) :=
  q.lo ≤ x ∧ x ≤ q.hi ∧ x % 2 = q.lo % 2

def Choice.Valid (q : Choice) := q.Allows q.n ∧ q.hi % 2 = q.lo % 2

def ofBlock (a b w n : Nat) : Choice :=
  ⟨low ((w + 2*b - 2)/(2*b-1)) w, n, high (w/(2*a+1)) w⟩

theorem valid_of_block (ab : a < b) (p : Block a b w n xs) :
    (ofBlock a b w n).Valid := by
  have := (rounded_counts_iff ab).mp ⟨xs, p⟩
  simp only [ofBlock, Choice.Valid, Choice.Allows, low, high] at this ⊢
  omega

theorem allows_iff (ab : a < b) :
    (ofBlock a b w n).Allows k ↔ ∃ xs, Block a b w k xs := by
  rw [rounded_counts_iff ab]
  simp only [Choice.Allows, ofBlock, low, high]
  omega

variable {qs : List Choice} {s : Nat}

def Good (qs : List Choice) := ∀ q ∈ qs, q.Valid
def lowerSum (qs : List Choice) := (qs.map Choice.lo).sum
def upperSum (qs : List Choice) := (qs.map Choice.hi).sum
def target (qs : List Choice) := qs.map Choice.n

def Picks : List Choice → List Nat → Prop
  | [], [] => True
  | q :: qs, x :: xs => q.Allows x ∧ Picks qs xs
  | _, _ => False

private theorem split_good {q : Choice} (ok : Good (q :: qs)) : q.Valid ∧ Good qs :=
  List.forall_mem_cons.mp ok

theorem picks_target (ok : Good qs) : Picks qs (target qs) := by
  induction qs with
  | nil => exact True.intro
  | cons q qs ih =>
    obtain ⟨hd, tl⟩ := split_good ok
    exact ⟨hd.1,ih tl⟩

theorem ranges (ok : Good qs) :
    lowerSum qs ≤ (target qs).sum ∧ (target qs).sum ≤ upperSum qs ∧
    (target qs).sum % 2 = lowerSum qs % 2 ∧ upperSum qs % 2 = lowerSum qs % 2 := by
  induction qs with
  | nil => simp [target, lowerSum, upperSum]
  | cons q qs ih =>
    obtain ⟨⟨⟨l,h,p⟩,par⟩,tail⟩ := split_good ok
    have := ih tail
    simp only [lowerSum, upperSum, target, List.map_cons, List.sum_cons] at this ⊢
    omega

/-- All permitted totals are attained by choices from the individual intervals. -/
theorem feasible (ok : Good qs) :
    (∃ xs, Picks qs xs ∧ xs.sum = s) ↔
      lowerSum qs ≤ s ∧ s ≤ upperSum qs ∧ s % 2 = lowerSum qs % 2 := by
  induction qs generalizing s with
  | nil =>
    constructor
    · rintro ⟨_ | ⟨x,xs⟩, pick, eq⟩
      · simp [lowerSum, upperSum, ← eq]
      · contradiction
    · simp [lowerSum, upperSum]
      rintro rfl _
      exact ⟨[], by simp [Picks]⟩
  | cons q qs ih =>
    obtain ⟨⟨⟨l,h,p⟩,par⟩,tail⟩ := split_good ok
    have bounds := ranges tail
    change _ ↔ q.lo + lowerSum qs ≤ s ∧ s ≤ q.hi + upperSum qs ∧
      s % 2 = (q.lo + lowerSum qs) % 2
    constructor
    · rintro ⟨_ | ⟨x,xs⟩, pick, eq⟩
      · contradiction
      obtain ⟨⟨ll,hh,pp⟩, rest⟩ := pick
      have := (ih tail (s:=xs.sum)).mp ⟨xs,rest,rfl⟩
      rw [List.sum_cons] at eq
      omega
    · intro total
      by_cases le : s ≤ q.lo + upperSum qs
      · obtain ⟨xs, pick, eq⟩ := (ih tail (s:=s-q.lo)).mpr (by omega)
        exact ⟨q.lo::xs, ⟨⟨Nat.le_refl _, by omega, rfl⟩, pick⟩, by rw [List.sum_cons]; omega⟩
      · obtain ⟨xs, pick, eq⟩ := (ih tail (s:=upperSum qs)).mpr (by omega)
        exact ⟨(s-upperSum qs)::xs, ⟨by unfold Choice.Allows; omega, pick⟩,
          by rw [List.sum_cons]; omega⟩

/-- The target can move in either direction precisely when some block can. -/
theorem flexibility (ok : Good qs) :
    ((∃ q ∈ qs, q.lo < q.n) ↔ lowerSum qs < (target qs).sum) ∧
    ((∃ q ∈ qs, q.n < q.hi) ↔ (target qs).sum < upperSum qs) := by
  induction qs with
  | nil => simp [target, lowerSum, upperSum]
  | cons q qs ih =>
    obtain ⟨⟨⟨l,h,p⟩,par⟩,tail⟩ := split_good ok
    have bounds := ranges tail
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, (ih tail).1, (ih tail).2]
    simp only [lowerSum, upperSum, target, List.map_cons, List.sum_cons] at bounds ⊢
    omega

/-- A pair of distinct positions in which one can rise and the other fall.
The tail excludes the current position, even when two values coincide. -/
def Exchange : List Choice → Prop
  | [] => False
  | q :: qs =>
    (q.n < q.hi ∧ ∃ r ∈ qs, r.lo < r.n) ∨
    (q.lo < q.n ∧ ∃ r ∈ qs, r.n < r.hi) ∨ Exchange qs

theorem exchange_iff (ok : Good qs) :
    Exchange qs ↔ ∃ xs, Picks qs xs ∧ xs.sum = (target qs).sum ∧ xs ≠ target qs := by
  induction qs with
  | nil =>
    constructor
    · intro h; contradiction
    · rintro ⟨_ | ⟨x,xs⟩, pick, _, ne⟩
      · exact (ne rfl).elim
      · contradiction
  | cons q qs ih =>
    obtain ⟨valid,tail⟩ := split_good ok
    obtain ⟨⟨l,h,p⟩,par⟩ := valid
    have bounds := ranges tail
    rw [Exchange, (flexibility tail).1, (flexibility tail).2]
    change _ ↔ ∃ xs, Picks (q :: qs) xs ∧ xs.sum = q.n + (target qs).sum ∧ xs ≠ q.n :: target qs
    constructor
    · rintro (up | down | later)
      · obtain ⟨xs, pick, eq⟩ := (feasible (s:=(target qs).sum-2) tail).mpr (by omega)
        refine ⟨(q.n+2)::xs, ⟨by unfold Choice.Allows; omega, pick⟩, ?_, ?_⟩
        · rw [List.sum_cons]; omega
        · intro h
          have := (List.cons.inj h).1
          omega
      · obtain ⟨xs, pick, eq⟩ := (feasible (s:=(target qs).sum+2) tail).mpr (by omega)
        refine ⟨(q.n-2)::xs, ⟨by unfold Choice.Allows; omega, pick⟩, ?_, ?_⟩
        · rw [List.sum_cons]; omega
        · intro h
          have := (List.cons.inj h).1
          omega
      · obtain ⟨xs, pick, eq, ne⟩ := (ih tail).mp later
        exact ⟨q.n::xs, ⟨⟨l,h,p⟩, pick⟩, by rw [List.sum_cons, eq],
          fun he => ne (List.cons.inj he).2⟩
    · rintro ⟨_ | ⟨x,xs⟩, pick, eq, ne⟩
      · contradiction
      obtain ⟨⟨ll,hh,pp⟩, rest⟩ := pick
      have := (feasible (s:=xs.sum) tail).mp ⟨xs,rest,rfl⟩
      rw [List.sum_cons] at eq
      by_cases same : x = q.n
      · subst x
        exact Or.inr (Or.inr ((ih tail).mpr ⟨xs,rest,by omega,
          fun he => ne (congrArg (List.cons q.n) he)⟩))
      · omega

/-- Uniqueness here concerns the vector of counts. For the choices within
each block, use the separate multiset test `rigid_iff`. -/
theorem unique_counts_iff (ok : Good qs) :
    (∀ xs, Picks qs xs → xs.sum = (target qs).sum → xs = target qs) ↔ ¬Exchange qs := by
  rw [exchange_iff ok]
  constructor
  · rintro f ⟨xs, pick, eq, ne⟩
    exact ne (f xs pick eq)
  · intro g xs pick eq
    exact Classical.byContradiction fun ne => g ⟨xs, pick, eq, ne⟩

/-- The interval test also detects empty blocks, including a zero floor
that would have to be rounded below zero to reach the requested parity. -/
theorem nonempty_iff (ab : a < b) :
    (∃ n xs, Block a b w n xs) ↔
    low ((w + 2*b - 2)/(2*b-1)) w ≤ high (w/(2*a+1)) w := by
  constructor
  · rintro ⟨n, xs, p⟩
    have := (rounded_counts_iff ab).mp ⟨xs,p⟩
    omega
  · intro le
    refine ⟨low ((w + 2*b - 2)/(2*b-1)) w, (rounded_counts_iff ab).mpr ?_⟩
    exact ⟨Nat.le_refl _, le, by unfold low; omega⟩

/-- Lower bound on nonnegative differences. Use the sum to recover
the parity of the integer difference before natural subtraction truncates. -/
def residualLow (total part : Choice) :=
  max ((total.lo + part.hi) % 2) (total.lo - part.hi)

/-- The prefix update in the counting algorithm. Subtract one block
from all possible totals and discard negative remainders. -/
theorem residual_iff {total part : Choice} (ht : total.Valid) (hp : part.Valid) :
    (∃ m, part.Allows m ∧ total.Allows (s+m)) ↔
      part.lo ≤ total.hi ∧ residualLow total part ≤ s ∧
      s ≤ total.hi - part.lo ∧ s % 2 = (total.lo + part.hi) % 2 := by
  unfold Choice.Valid Choice.Allows at ht hp
  unfold Choice.Allows residualLow
  constructor
  · rintro ⟨m, pick, rem⟩
    omega
  · intro interval
    by_cases h : total.lo ≤ s + part.lo
    · exact ⟨part.lo, by omega⟩
    · exact ⟨total.lo-s, by omega⟩

/-- Meeting two feasible intervals at the final block. -/
theorem overlap_iff {p q : Choice} (hp : p.Valid) (hq : q.Valid) :
    (∃ n, p.Allows n ∧ q.Allows n) ↔
      max p.lo q.lo ≤ min p.hi q.hi ∧ p.lo % 2 = q.lo % 2 := by
  unfold Choice.Valid Choice.Allows at hp hq
  unfold Choice.Allows
  constructor
  · rintro ⟨n, pick, pick'⟩
    omega
  · intro interval
    exact ⟨max p.lo q.lo, by omega⟩


/-! ## Joint test for a list of blocks -/

/-- A reference block from (a,b], with its actual entries. -/
structure Segment where
  a : Nat
  b : Nat
  xs : List Nat
  ab : a < b
  within : ∀ x ∈ xs, a < x ∧ x ≤ b

def Segment.Fits (d : Segment) (ys : List Nat) :=
  Block d.a d.b (weight d.xs) ys.length ys

def Segment.interval (d : Segment) :=
  ofBlock d.a d.b (weight d.xs) d.xs.length

def Segment.Rigid (d : Segment) :=
  margin d.xs.length (d.a+1) d.b ((weight d.xs+d.xs.length)/2) ≤ 1

theorem Segment.fits (d : Segment) : d.Fits d.xs := ⟨rfl,rfl,d.within⟩

theorem Segment.rigid_iff (d : Segment) :
    (∀ ys, d.Fits ys → ys.length = d.xs.length → ys.Perm d.xs) ↔ d.Rigid := by
  unfold Rigid
  rw [← ReadingCounts.rigid_iff d.fits]
  constructor
  · exact fun f ys h => f ys ⟨rfl,h.2⟩ h.1
  · exact fun f ys h len => f ys ⟨len,h.2⟩

def intervals (ds : List Segment) := ds.map Segment.interval
def sizes (ys : List (List Nat)) := ys.map List.length

def Fits : List Segment → List (List Nat) → Prop
  | [], [] => True
  | d :: ds, y :: ys => d.Fits y ∧ Fits ds ys
  | _, _ => False

/-- Each individual block agrees up to reordering its entries. -/
def Same : List Segment → List (List Nat) → Prop
  | [], [] => True
  | d :: ds, y :: ys => y.Perm d.xs ∧ Same ds ys
  | _, _ => False

variable {ds : List Segment} {ys : List (List Nat)}

theorem intervals_good (ds : List Segment) : Good (intervals ds) := by
  intro q mem
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
  exact valid_of_block d.ab d.fits

theorem fits_iff_picks :
    (∃ ys, Fits ds ys ∧ sizes ys = xs) ↔ Picks (intervals ds) xs := by
  induction ds generalizing xs with
  | nil =>
    constructor
    · rintro ⟨_ | ⟨y,ys⟩, fit, rfl⟩
      · exact True.intro
      · contradiction
    · cases xs with
      | nil => exact fun _ => ⟨[], True.intro, rfl⟩
      | cons => intro h; contradiction
  | cons d ds ih =>
    constructor
    · rintro ⟨_ | ⟨y,ys⟩, fit, rfl⟩
      · contradiction
      obtain ⟨hd,tl⟩ := fit
      exact ⟨(allows_iff d.ab).mpr ⟨y,hd⟩, ih.mp ⟨ys,tl,rfl⟩⟩
    · cases xs with
      | nil => intro h; contradiction
      | cons x xs =>
        rintro ⟨hd,tl⟩
        obtain ⟨y, len, ok⟩ := (allows_iff d.ab).mp hd
        obtain ⟨ys,fit,rfl⟩ := ih.mpr tl
        exact ⟨y::ys, ⟨⟨rfl,ok⟩,fit⟩, congrArg (fun m => m :: sizes ys) len⟩

theorem same_sizes (eq : Same ds ys) : sizes ys = target (intervals ds) := by
  induction ds generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => contradiction
  | cons d ds ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hd,tl⟩ := eq
      exact congr (congrArg List.cons hd.length_eq) (ih tl)

theorem fixed_sizes_iff :
    (∀ ys, Fits ds ys → sizes ys = target (intervals ds) → Same ds ys) ↔
    ∀ d ∈ ds, d.Rigid := by
  induction ds with
  | nil =>
    constructor
    · simp
    · intro _ ys h _
      cases ys with
      | nil => exact True.intro
      | cons => contradiction
  | cons d ds ih =>
    rw [List.forall_mem_cons, ← d.rigid_iff, ← ih]
    constructor
    · intro f
      constructor
      · intro y fit len
        obtain ⟨ys,ok,same⟩ := fits_iff_picks.mpr (picks_target (intervals_good ds))
        have res := f (y :: ys) ⟨fit,ok⟩ (congr (congrArg List.cons len) same)
        exact res.1
      · intro ys fit eq
        have res := f (d.xs :: ys) ⟨d.fits,fit⟩ (congrArg (List.cons d.xs.length) eq)
        exact res.2
    · rintro ⟨hd,tl⟩ (_ | ⟨y,ys⟩) fit eq
      · contradiction
      obtain ⟨fy,fys⟩ := fit
      change y.length :: sizes ys = d.xs.length :: target (intervals ds) at eq
      obtain ⟨len,rest⟩ := List.cons.inj eq
      exact ⟨hd y fy len,tl ys fys rest⟩

/-- At fixed total count, the reference blocks are simultaneously unique
iff each is locally rigid and no two can exchange a step. -/
theorem unique_blocks_iff :
    (∀ ys, Fits ds ys → (sizes ys).sum = (target (intervals ds)).sum → Same ds ys) ↔
      (∀ d ∈ ds, d.Rigid) ∧ ¬Exchange (intervals ds) := by
  rw [← fixed_sizes_iff, ← unique_counts_iff (intervals_good ds)]
  constructor
  · intro f
    constructor
    · exact fun ys fit eq => f ys fit (congrArg List.sum eq)
    · intro ns pick eq
      obtain ⟨ys,fit,rfl⟩ := fits_iff_picks.mpr pick
      exact same_sizes (f ys fit eq)
  · rintro ⟨rigid,counts⟩ ys fit eq
    exact rigid ys fit (counts _ (fits_iff_picks.mp ⟨ys,fit,rfl⟩) eq)

end PrimeGeometry.Squares.ReadingCounts
