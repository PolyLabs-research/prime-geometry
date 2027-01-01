import ReadingWindows

/-!
# Feasibility of the repeat suffix

A segment is a pair (length, mass). The length is positive. Its mass
is the increase in a capped sum over that many consecutive caps.
The slopes between consecutive caps must be nonincreasing natural
numbers. The floor of a segment's mean is the largest possible final
slope, and flat segments attain all these bounds simultaneously.
-/

namespace PrimeGeometry.Squares.ReadingSlopes

open ReadingWindows (capped)

abbrev Segments := List (Nat × Nat)

def Valid (ss : Segments) := ∀ s ∈ ss, 0 < s.1

def width : Segments → Nat
  | [] => 0
  | (n,_) :: tail => n + width tail

def mass : Segments → Nat
  | [] => 0
  | (_,m) :: tail => m + mass tail

/-- Segment lengths and sums constrain the entire supplied list of slopes. -/
inductive Blocks : Segments → List Nat → Prop where
  | nil : Blocks [] []
  | cons {n m : Nat} {ss : Segments} {x y : List Nat} :
      x.length = n → x.sum = m → Blocks ss y →
      Blocks ((n,m) :: ss) (x ++ y)

def Fits (R : Nat) (ss : Segments) : Prop :=
  ∃ z, Blocks ss z ∧ z.Pairwise (· ≥ ·) ∧ ∀ x ∈ z, x ≤ R

/-- An incoming slope bound R supplies capacity n*R. The outgoing
    bound is the integer quotient m/n. -/
def Follows : Nat → Segments → Prop
  | _, [] => True
  | R, (n,m) :: tail => m ≤ n*R ∧ Follows (m/n) tail

/-- No incoming constraint on the first segment. -/
def Chain : Segments → Prop
  | [] => True
  | (n,m) :: tail => Follows (m/n) tail

/-- Place the remainder as one extra unit on each of the first slopes. -/
def flat (n m : Nat) : List Nat :=
  List.replicate (m%n) (m/n+1) ++ List.replicate (n-m%n) (m/n)

theorem flat_length {n : Nat} (pos : 0 < n) (m : Nat) : (flat n m).length = n := by
  have := Nat.mod_lt m pos
  rw [flat,List.length_append,List.length_replicate,List.length_replicate]
  omega

theorem flat_sum {n : Nat} (pos : 0 < n) (m : Nat) : (flat n m).sum = m := by
  have lim := Nat.mod_lt m pos
  have size : m%n + (n-m%n) = n := by omega
  have parts := Nat.add_mul (m%n) (n-m%n) (m/n)
  rw [size] at parts
  have eq := Nat.mod_add_div m n
  rw [flat,List.sum_append,List.sum_replicate_nat,List.sum_replicate_nat,Nat.mul_succ]
  omega

theorem flat_sorted (n m : Nat) : (flat n m).Pairwise (· ≥ ·) := by
  rw [flat,List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (.inr (by omega)),
    List.pairwise_replicate.mpr (.inr (by omega)),?_⟩
  intro a ha b hb
  rw [List.mem_replicate] at ha hb
  omega

theorem flat_bounds {n m R : Nat} (pos : 0 < n) (fits : m ≤ n*R) :
    ∀ x ∈ flat n m, m/n ≤ x ∧ x ≤ R := by
  have h := Nat.mod_add_div m n
  intro x hx
  rw [flat,List.mem_append,List.mem_replicate,List.mem_replicate] at hx
  rcases hx with ⟨many,rfl⟩ | ⟨_,rfl⟩
  · have strict : n*(m/n) < n*R := by omega
    exact ⟨by omega,Nat.lt_of_mul_lt_mul_left strict⟩
  · exact ⟨Nat.le_refl _,Nat.le_of_mul_le_mul_left (by omega : n*(m/n) ≤ n*R) pos⟩

private theorem capacity {z : List Nat} {R : Nat} (bound : ∀ x ∈ z, x ≤ R) :
    z.sum ≤ z.length*R := by
  induction z with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at bound
    have := ih bound.2
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- No nonincreasing continuation can start above the previous
    segment's integer mean. -/
theorem continuation {z : List Nat} {r : Nat} (pos : 0 < z.length)
    (bound : ∀ x ∈ z, r ≤ x) : r ≤ z.sum / z.length := by
  rw [Nat.le_div_iff_mul_le pos, Nat.mul_comm]
  clear pos
  induction z with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at bound
    have := ih bound.2
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

variable {ss : Segments} {R n m : Nat}

/-- The reverse transition used by the suffix test is exact. -/
theorem prepend (pos : 0 < n) :
    Fits R ((n,m) :: ss) ↔ m ≤ n*R ∧ Fits (m/n) ss := by
  constructor
  · rintro ⟨z,blocks,ord,lim⟩
    cases blocks with
    | @cons _ _ _ x y len wt rest =>
      rw [List.pairwise_append] at ord
      have first := capacity (z := x) (R := R)
        (fun d hd => lim d (List.mem_append.mpr (Or.inl hd)))
      rw [len,wt] at first
      refine ⟨first,y,rest,ord.2.1,?_⟩
      intro b hb
      have last := continuation (z := x) (r := b) (by omega)
        (fun a ha => ord.2.2 a ha b hb)
      rwa [len,wt] at last
  · rintro ⟨fit,y,rest,ord,lim⟩
    have bounds := flat_bounds pos fit
    refine ⟨flat n m ++ y, .cons (flat_length pos m) (flat_sum pos m) rest,
      List.pairwise_append.mpr ⟨flat_sorted n m,ord,?_⟩,?_⟩
    · intro a ha b hb
      exact Nat.le_trans (lim b hb) (bounds a ha).1
    · intro a ha
      rcases List.mem_append.mp ha with x | x
      · exact (bounds a x).2
      · have prev := lim a x
        have h := Nat.mod_add_div m n
        have le := Nat.le_of_mul_le_mul_left (by omega : n*(m/n) ≤ n*R) pos
        omega

theorem feasible (valid : Valid ss) : Fits R ss ↔ Follows R ss := by
  induction ss generalizing R with
  | nil =>
    exact ⟨fun _ => trivial, fun _ => ⟨[],.nil,by simp⟩⟩
  | cons pair tail ih =>
    obtain ⟨l,s⟩ := pair
    rw [Valid,List.forall_mem_cons] at valid
    rw [prepend valid.1, ih valid.2,Follows]

/-- With no initial bound, exactly the adjacent inequalities remain. -/
theorem chain_iff (valid : Valid ss) :
    Chain ss ↔ ∃ z, Blocks ss z ∧ z.Pairwise (· ≥ ·) := by
  cases ss with
  | nil => exact ⟨fun _ => ⟨[],.nil,by simp⟩,fun _ => trivial⟩
  | cons pair tail =>
    obtain ⟨l,s⟩ := pair
    rw [Valid,List.forall_mem_cons] at valid
    have pos : 0 < l := valid.1
    rw [Chain,← feasible valid.2]
    constructor
    · intro fit
      have bound : s ≤ l*s := by
        have := Nat.mul_le_mul_right s pos
        rwa [Nat.one_mul] at this
      obtain ⟨z,b,o,_⟩ := (prepend pos).mpr ⟨bound,fit⟩
      exact ⟨z,b,o⟩
    · rintro ⟨z,b,o⟩
      have fit : Fits z.sum ((l,s)::tail) :=
        ⟨z,b,o,fun _ m => PrimeGeometry.Squares.cost_le m⟩
      exact ((prepend pos).mp fit).2


/-! ## The correspondence between slopes and repeat lists -/

/-- A repeat of size d contributes one to each of the first d slopes. -/
def slope (V : List Nat) (j : Nat) := (V.filter (fun d => j < d)).length

private theorem step (V : List Nat) (j : Nat) :
    capped (j+1) V = capped j V + slope V j := by
  unfold capped slope
  induction V with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq]
    split <;> (try simp only [List.length_cons]) <;> omega

private theorem slope_le (V : List Nat) {a b : Nat} (h : a ≤ b) :
    slope V b ≤ slope V a := by
  unfold slope
  induction V with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

def columns (V : List Nat) (j : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => slope V j :: columns V (j+1) n

private theorem columns_append (V : List Nat) (j n r : Nat) :
    columns V j (n+r) = columns V j n ++ columns V (j+n) r := by
  induction n generalizing j with
  | zero => simp [columns]
  | succ n ih =>
    rw [Nat.succ_add,columns,columns,List.cons_append,ih]
    rw [show j+1+n = j+(n+1) by omega]

private theorem columns_bound (V : List Nat) (j n : Nat) :
    ∀ x ∈ columns V j n, x ≤ slope V j := by
  induction n generalizing j with
  | zero => simp [columns]
  | succ n ih =>
    rw [columns,List.forall_mem_cons]
    exact ⟨Nat.le_refl _,fun x hx => Nat.le_trans (ih (j+1) _ hx) (slope_le V (by omega))⟩

theorem columns_sorted (V : List Nat) (j n : Nat) :
    (columns V j n).Pairwise (· ≥ ·) := by
  induction n generalizing j with
  | zero => simp [columns]
  | succ n ih =>
    rw [columns,List.pairwise_cons]
    exact ⟨fun x hx => Nat.le_trans (columns_bound V (j+1) _ x hx)
      (slope_le V (by omega)),ih (j+1)⟩

theorem columns_mass (V : List Nat) (j n : Nat) :
    (columns V j n).length = n ∧
      capped (j+n) V = capped j V + (columns V j n).sum := by
  induction n generalizing j with
  | zero => simp [columns]
  | succ n ih =>
    obtain ⟨len,wt⟩ := ih (j+1)
    rw [columns,List.length_cons,len,List.sum_cons]
    rw [show j + (n+1) = j+1+n by omega,wt,step V j]
    omega

private theorem add_one (v : List Nat) (j : Nat) :
    capped (j+1) (v.map Nat.succ) = v.length + capped j v := by
  unfold capped
  induction v with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

private theorem add_mass (v : List Nat) : (v.map Nat.succ).sum = v.sum + v.length := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,ih]
    omega

private theorem cap_zero (V : List Nat) : capped 0 V = 0 := by
  unfold capped
  induction V with
  | nil => simp
  | cons d v ih => rw [List.map_cons,List.sum_cons,ih,Nat.zero_min]

private theorem cap_full (V : List Nat) {j : Nat} (h : V.sum ≤ j) : capped j V = V.sum := by
  unfold capped
  induction V with
  | nil => simp
  | cons d v ih =>
    rw [List.sum_cons] at h
    rw [List.map_cons,List.sum_cons,List.sum_cons,ih (by omega)]
    omega

/-- Construct positive repeat sizes by giving every existing row one
    more unit and creating exactly the extra one-unit rows required. -/
theorem repeats {z : List Nat} (ord : z.Pairwise (· ≥ ·)) :
    ∃ V : List Nat, (∀ d ∈ V, 0 < d) ∧ V.sum = z.sum ∧
      (∀ R, (∀ x ∈ z, x ≤ R) → V.length ≤ R) ∧
      ∀ j, capped j V = (z.take j).sum := by
  induction z with
  | nil => exact ⟨[], by simp [capped]⟩
  | cons x xs ih =>
    obtain ⟨lim,sorted⟩ := List.pairwise_cons.mp ord
    obtain ⟨v,_,wt,bnd,eq⟩ := ih sorted
    have cap : v.length ≤ x := bnd x lim
    let V := v.map Nat.succ ++ List.replicate (x-v.length) 1
    have size : V.length = x := by
      unfold V
      rw [List.length_append,List.length_map,List.length_replicate]
      omega
    refine ⟨V,?_,?_,?_,?_⟩
    · intro d hd
      rcases List.mem_append.mp hd with left | right
      · obtain ⟨t,_,rfl⟩ := List.mem_map.mp left
        omega
      · have := (List.mem_replicate.mp right).2
        omega
    · unfold V
      rw [List.sum_append,List.sum_replicate_nat,Nat.mul_one,add_mass,List.sum_cons]
      omega
    · intro R bound
      rw [size]
      exact bound _ List.mem_cons_self
    · intro j
      cases j with
      | zero => rw [cap_zero]; simp
      | succ j =>
        have step1 := add_one v j
        rw [eq] at step1
        unfold V capped
        rw [List.map_append,List.sum_append,List.map_replicate,
          List.sum_replicate_nat, Nat.min_eq_right (show 1 ≤ j+1 by omega), Nat.mul_one,
          List.take_succ_cons,List.sum_cons]
        unfold capped at step1
        omega


/-- Starting from cap j, each prescribed mass is the difference of
    capped sums at the endpoints of the corresponding segment. -/
def Matches (V : List Nat) (j : Nat) : Segments → Prop
  | [] => True
  | (n,m) :: tail => capped (j+n) V = capped j V + m ∧ Matches V (j+n) tail

variable {V z : List Nat} {j : Nat}

theorem realized (eq : Matches V j ss) : Blocks ss (columns V j (width ss)) := by
  induction ss generalizing j with
  | nil => exact Blocks.nil
  | cons pair tail ih =>
    obtain ⟨l,s⟩ := pair
    rw [Matches] at eq
    rw [width,columns_append]
    obtain ⟨len,wt⟩ := columns_mass V j l
    exact Blocks.cons len (by omega) (ih eq.2)

theorem Blocks.totals (blocks : Blocks ss z) :
    z.length = width ss ∧ z.sum = mass ss := by
  induction blocks with
  | nil => exact ⟨rfl,rfl⟩
  | cons len wt _ ih =>
    rw [List.length_append,List.sum_append,width,mass,len,wt,ih.1,ih.2]
    trivial

private theorem matched (blocks : Blocks ss z)
    (eq : ∀ t, capped (j+t) V = capped j V + (z.take t).sum) : Matches V j ss := by
  induction blocks generalizing j with
  | nil => trivial
  | @cons n m tail x y len wt rest ih =>
    have first := eq n
    rw [List.take_append_of_le_length (by omega : n ≤ x.length),
      List.take_of_length_le (by omega : x.length ≤ n),wt] at first
    rw [Matches]
    refine ⟨first,ih ?_⟩
    intro t
    have h := eq (n+t)
    rw [List.take_append,List.take_of_length_le (by omega : x.length ≤ n+t),
      show n+t-x.length = t by omega,List.sum_append,wt,← Nat.add_assoc] at h
    omega

/-- Any bounded sequence of compatible masses is realised by positive
    repeat sizes. The incoming bound limits the number of repeats. -/
theorem follows_iff_repeats (valid : Valid ss) :
    Follows R ss ↔ ∃ V : List Nat, (∀ d ∈ V, 0 < d) ∧ V.length ≤ R ∧
      V.sum = mass ss ∧ Matches V 0 ss := by
  rw [← feasible valid]
  constructor
  · rintro ⟨z,blocks,ord,lim⟩
    obtain ⟨v,pos,wt,len,eq⟩ := repeats ord
    refine ⟨v,pos,len R lim,wt.trans blocks.totals.2,matched blocks ?_⟩
    intro t
    rw [cap_zero,Nat.zero_add,Nat.zero_add,eq]
  · rintro ⟨v,_,len,_,eq⟩
    refine ⟨_,realized eq,columns_sorted _ _ _,?_⟩
    intro x hx
    have le : slope v 0 ≤ v.length := List.length_filter_le _ _
    exact Nat.le_trans (columns_bound _ _ _ _ hx) (Nat.le_trans le len)

/-- Without the incoming bound, existence of a repeat list is equivalent
    to checking each new segment against the preceding integer mean. -/
theorem chain_iff_repeats (valid : Valid ss) :
    Chain ss ↔ ∃ V : List Nat, (∀ d ∈ V, 0 < d) ∧
      V.sum = mass ss ∧ Matches V 0 ss := by
  rw [chain_iff valid]
  constructor
  · rintro ⟨z,blocks,ord⟩
    obtain ⟨v,pos,wt,_,eq⟩ := repeats ord
    refine ⟨v,pos,wt.trans blocks.totals.2,matched blocks ?_⟩
    intro t
    rw [cap_zero,Nat.zero_add,Nat.zero_add,eq]
  · rintro ⟨v,_,_,eq⟩
    exact ⟨_,realized eq,columns_sorted _ _ _⟩


/-! ## The final test for a proposed repeat total -/

/-- Bound after processing the segments in order of increasing cap. -/
def lastBound : Nat → Segments → Nat
  | R, [] => R
  | _, (n,m) :: tail => lastBound (m/n) tail

theorem follows_append :
    Follows R (ss ++ [(n,m)]) ↔ Follows R ss ∧ m ≤ n * lastBound R ss := by
  induction ss generalizing R with
  | nil => simp [Follows,lastBound]
  | cons pair tail ih =>
    obtain ⟨l,s⟩ := pair
    rw [List.cons_append,Follows,ih,Follows,lastBound,and_assoc]

theorem Matches.total (eq : Matches V j ss) :
    capped (j+width ss) V = capped j V + mass ss := by
  induction ss generalizing j with
  | nil => simp [width,mass]
  | cons pair tail ih =>
    obtain ⟨l,s⟩ := pair
    rw [Matches] at eq
    rw [width,mass,← Nat.add_assoc,ih eq.2,eq.1,Nat.add_assoc]

theorem matches_append :
    Matches V j (ss ++ [(n,m)]) ↔ Matches V j ss ∧
      capped (j+width ss+n) V = capped (j+width ss) V + m := by
  induction ss generalizing j with
  | nil => simp [width,Matches]
  | cons pair tail ih =>
    obtain ⟨l,s⟩ := pair
    rw [List.cons_append,Matches,ih,Matches,width,← Nat.add_assoc j l,and_assoc]

private theorem cap_le (V : List Nat) (j : Nat) : capped j V ≤ V.sum := by
  unfold capped
  induction V with
  | nil => simp
  | cons d v ih => rw [List.map_cons,List.sum_cons,List.sum_cons]; omega

private theorem mass_append (ss : Segments) (n m : Nat) :
    mass (ss ++ [(n,m)]) = mass ss + m := by
  induction ss with
  | nil => simp [mass]
  | cons pair tail ih =>
    obtain ⟨l,s⟩ := pair
    rw [List.cons_append,mass,ih,mass,Nat.add_assoc]

/-- The positive repeat lists of proposed total U can extend a recorded
    suffix precisely when the remaining mass fits into the remaining
    U-width columns with the final slope bound. -/
theorem possible_bounded {U : Nat} (valid : Valid ss) (room : width ss < U) :
    (∃ V : List Nat, (∀ d ∈ V, 0 < d) ∧ V.length ≤ R ∧
      V.sum = U ∧ Matches V 0 ss) ↔
    Follows R ss ∧ mass ss ≤ U ∧ U-mass ss ≤ (U-width ss) * lastBound R ss := by
  let more := ss ++ [(U-width ss,U-mass ss)]
  have ok : Valid more := by
    intro pair hp
    rcases List.mem_append.mp hp with old | final
    · exact valid _ old
    · rw [List.mem_singleton] at final
      subst pair
      exact Nat.sub_pos_of_lt room
  have size (le : mass ss ≤ U) : mass more = U := by
    unfold more
    rw [mass_append]
    omega
  constructor
  · rintro ⟨v,pos,len,wt,eq⟩
    have atEnd := eq.total
    rw [Nat.zero_add,cap_zero,Nat.zero_add] at atEnd
    have le : mass ss ≤ U := by have := cap_le v (width ss); omega
    have last : Matches v 0 more := by
      unfold more
      rw [matches_append,Nat.zero_add,show width ss + (U-width ss) = U by omega,
        cap_full v (by omega : v.sum ≤ U),atEnd]
      exact ⟨eq,by omega⟩
    have step := (follows_iff_repeats (R := R) ok).mpr
      ⟨v,pos,len,wt.trans (size le).symm,last⟩
    obtain ⟨before,after⟩ := follows_append.mp step
    exact ⟨before,le,after⟩
  · rintro ⟨before,le,after⟩
    have step : Follows R more := follows_append.mpr ⟨before,after⟩
    obtain ⟨v,pos,len,wt,eq⟩ := (follows_iff_repeats ok).mp step
    exact ⟨v,pos,len,wt.trans (size le),(matches_append.mp eq).1⟩

/-- At the start of the suffix, a bound at least U is automatic for
    repeat lists of total U. This includes the empty suffix. -/
theorem possible {U : Nat} (valid : Valid ss) (room : width ss < U) (budget : U ≤ R) :
    (∃ V : List Nat, (∀ d ∈ V, 0 < d) ∧ V.sum = U ∧ Matches V 0 ss) ↔
    Follows R ss ∧ mass ss ≤ U ∧ U-mass ss ≤ (U-width ss) * lastBound R ss := by
  rw [← possible_bounded valid room]
  constructor
  · rintro ⟨v,pos,wt,eq⟩
    have len : v.length ≤ v.sum := by
      clear wt eq
      induction v with
      | nil => simp
      | cons d v ih =>
        rw [List.forall_mem_cons] at pos
        have := ih pos.2
        rw [List.length_cons,List.sum_cons]
        omega
    exact ⟨v,pos,by omega,wt,eq⟩
  · rintro ⟨v,pos,_,wt,eq⟩
    exact ⟨v,pos,wt,eq⟩

end PrimeGeometry.Squares.ReadingSlopes
