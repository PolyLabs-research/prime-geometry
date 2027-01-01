import SquareOffsets

/-!
# The half-length cutoff fails at 293445

At height 765 and surplus 450, a triple supplying the twelfth power
of five needs a step multiplier divisible by 625, a distance 390625
to one endpoint, and no multiplier divisible by five at the remote
index. We classify *all* positive cost lists with this geometry.
The period argument using these conditions is in CUTOFF.md.
-/

namespace PrimeGeometry.Squares.Cutoff

def mult (v : List Nat) (j : Nat) := 2*j+1+2*copies 765 j v

def Free (v : List Nat) (i : Nat) :=
  ∀ z, z < 765 → (i = z ∨ i = z+1) → mult v z % 5 ≠ 0

def Hit (h v : List Nat) (i j b : Nat) :=
  i ≤ 765 ∧ j < 765 ∧ (b = j ∨ b = j+1) ∧ i ≠ j ∧ i ≠ j+1 ∧
  mult v j % 625 = 0 ∧ Free v i ∧
  (offset 765 h v i = offset 765 h v b + 390625 ∨
   offset 765 h v b = offset 765 h v i + 390625)

private theorem none {i : Nat} {v : List Nat} (small : ∀ d ∈ v, i+d < 765) :
    copies 765 i v = 0 := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [List.forall_mem_cons] at small
    simp [copies, Nat.not_le.mpr small.1, ih small.2]

private theorem weight {j : Nat} (hj : j < 765) (v : List Nat) :
    (765-j) * copies 765 j v ≤ v.sum := by
  induction v with
  | nil => simp [copies]
  | cons d v ih =>
    simp only [List.sum_cons,copies,Nat.mul_add]
    split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

private theorem one_large {j : Nat} (hj : j < 765) {v : List Nat}
    {d : Nat} (mem : d ∈ v) (large : 765 ≤ j+d) :
    d + copies 765 j v ≤ v.sum+1 := by
  induction v with
  | nil => simp at mem
  | cons a v ih =>
    simp only [List.sum_cons,copies]
    rcases List.mem_cons.mp mem with eq | rest
    · have := Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0 < 765-j by omega)) (weight hj v)
      split <;> omega
    · have := ih rest
      split <;> omega

set_option maxHeartbeats 750000 in
private theorem place {v : List Nat} (cost : v.sum ≤ 450)
    {j : Nat} (hj : j < 765) (hm : mult v j % 625 = 0) :
    j = 312 ∧ copies 765 j v = 0 ∨
    j = 763 ∧ copies 765 j v = 174 ∨
    j = 764 ∧ copies 765 j v = 173 := by
  have cap := weight hj v
  have count := Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0 < 765-j by omega)) cap
  have eq := Nat.mod_add_div (mult v j) 625
  rw [hm, Nat.zero_add] at eq
  clear hm
  generalize mult v j / 625 = q at eq
  unfold mult at eq
  have bounds : 1 ≤ q ∧ q ≤ 3 := by omega
  have cases : j + copies 765 j v = 312 ∨ j + copies 765 j v = 937 := by
    have : q = 1 ∨ q = 2 ∨ q = 3 := by clear eq; omega
    rcases this with rfl|rfl|rfl <;> omega
  clear eq
  rcases cases with low|high
  · have zero := none (i := j) (v := v) (by intro d hd; have := cost_le hd; omega)
    omega
  have many : 173 ≤ copies 765 j v := by omega
  have := Nat.mul_le_mul_left (765-j) many
  omega

private theorem corrections (i : Nat) (hi : i ≤ 765) (h v : List Nat) :
    upper i h ≤ 2*h.sum ∧ lower 765 i v ≤ 2*v.sum ∧ lower 765 i v % 2 = 0 := by
  constructor
  · induction h with
    | nil => simp [upper]
    | cons a h ih => simp only [List.sum_cons,upper]; split <;> omega
  · induction v with
    | nil => simp [lower]
    | cons d v ih => simp only [List.sum_cons,lower]; omega

private theorem window {h v : List Nat} (cost : h.sum+v.sum = 450)
    {i : Nat} (hi : i ≤ 765) :
    585225 ≤ offset 765 h v i + i^2 ∧ offset 765 h v i + i^2 ≤ 586125 := by
  have eq := offset_identity (k := 765) (h := h) (v := v) (by omega) hi
  have := corrections i hi h v
  omega

private theorem mono (v : List Nat) : copies 765 763 v ≤ copies 765 764 v := by
  induction v with
  | nil => simp [copies]
  | cons d v ih => simp only [copies]; split <;> split <;> omega

set_option maxHeartbeats 1200000 in
private theorem near_end {h v : List Nat} (cost : h.sum+v.sum = 450)
    {i j b : Nat} (hit : Hit h v i j b)
    (endj : j = 763 ∧ copies 765 j v = 174 ∨ j = 764 ∧ copies 765 j v = 173) : False := by
  obtain ⟨hi,hj,hb,_,_,_,free,dist⟩ := hit
  have wi := window cost hi
  have wb := window cost (show b ≤ 765 by omega)
  have bmin := Nat.pow_le_pow_left (show 763 ≤ b by omega) 2
  have bmax := Nat.pow_le_pow_left (show b ≤ 765 by omega) 2
  have imax := Nat.pow_le_pow_left hi 2
  have ilo : 436 ≤ i := by
    by_cases lt : i ≤ 435
    · have := Nat.pow_le_pow_left lt 2
      omega
    omega
  have ihi : i ≤ 442 := by
    by_cases lt : 443 ≤ i
    · have := Nat.pow_le_pow_left lt 2
      omega
    omega
  have count := Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0 < 765-j by omega)) (weight hj v)
  have small (d : Nat) (hd : d ∈ v) : d ≤ 278 := by
    by_cases big : 765 ≤ j+d
    · have := one_large hj hd big
      omega
    omega
  have ub := (upper_zero b h).mpr (by intro a ha; have := cost_le ha; omega)
  have ui := (upper_zero i h).mpr (by intro a ha; have := cost_le ha; omega)
  have li := (lower_zero 765 i v).mpr (by intro d hd; have := small d hd; omega)
  have xi := offset_identity (k := 765) (h := h) (v := v) (by omega) hi
  have xb := offset_identity (k := 765) (h := h) (v := v) (by omega) (show b ≤ 765 by omega)
  have par := (corrections b (by omega) h v).2.2
  have lc := (corrections 765 (by decide) h v).2.1
  have c1 : lower 765 764 v = lower 765 763 v + 2*copies 765 763 v := lower_step 765 763 v
  have c2 : lower 765 765 v = lower 765 764 v + 2*copies 765 764 v := lower_step 765 764 v
  have c3 := mono v
  have cm : 173 ≤ copies 765 764 v := by rcases endj with ⟨rfl,eq⟩|⟨rfl,eq⟩ <;> omega
  have l1 : lower 765 764 v ≤ 554 := by omega
  have l2 : j = 763 → lower 765 763 v ≤ 204 := by intro hjj; subst j; omega
  have z : copies 765 i v = 0 := none (by intro d hd; have := small d hd; omega)
  have avoid := free i (by omega) (Or.inl rfl)
  unfold mult at avoid
  have poss : (b = 763 ∧ 191544 ≤ i^2 ∧ i^2 ≤ 191748) ∨
      (b = 764 ∧ 193071 ≤ i^2 ∧ i^2 ≤ 193625 ∧ i^2%2 = 1) ∨
      (b = 765 ∧ 194946 ≤ i^2) := by
    have cases : (b = 763 ∧ j = 763) ∨ b = 764 ∨ (b = 765 ∧ j = 764) := by omega
    rcases cases with ⟨rfl,rfl⟩|rfl|⟨rfl,rfl⟩ <;> omega
  rcases poss with h|h|h
  · by_cases lo : i ≤ 437
    · have := Nat.pow_le_pow_left lo 2
      omega
    have := Nat.pow_le_pow_left (show 438 ≤ i by omega) 2
    omega
  · by_cases lo : i ≤ 439
    · have := Nat.pow_le_pow_left lo 2
      omega
    by_cases hi' : 441 ≤ i
    · have := Nat.pow_le_pow_left hi' 2
      omega
    rw [show i = 440 by omega] at h
    omega
  · have := Nat.pow_le_pow_left (show i ≤ 441 by omega) 2
    omega

private theorem horizontal (h : List Nat) (pos : ∀ a ∈ h, 0 < a) (big : 0 < upper 312 h) :
    upper 312 h + 1 ≤ 2*h.sum ∧
    (upper 312 h + 1 = 2*h.sum → h = [h.sum] ∧ 313 ≤ h.sum) := by
  induction h with
  | nil => simp [upper] at big
  | cons a h ih =>
    rw [List.forall_mem_cons] at pos
    rw [upper] at big ⊢
    rw [List.sum_cons]
    by_cases rem : 0 < upper 312 h
    · have := (ih pos.2 rem).1
      split <;> split at big <;> constructor <;> first | omega | intro; omega
    have nil : h.sum = 0 → h = [] := by
      intro z
      cases h with
      | nil => rfl
      | cons a h =>
        have := pos.2 a (by simp)
        rw [List.sum_cons] at z
        omega
    split at big
    · split
      · refine ⟨by omega, fun eq => ?_⟩
        rw [nil (by omega),List.sum_nil,Nat.add_zero]
        exact ⟨rfl, by omega⟩
      · omega
    · omega

private theorem vertical (v : List Nat) (pos : ∀ d ∈ v, 0 < d) (big : 0 < lower 765 698 v) :
    lower 765 698 v + 134 ≤ 2*v.sum ∧
    (lower 765 698 v + 134 = 2*v.sum → v = [v.sum] ∧ 68 ≤ v.sum) := by
  induction v with
  | nil => simp [lower] at big
  | cons d v ih =>
    rw [List.forall_mem_cons] at pos
    rw [lower] at big ⊢
    rw [List.sum_cons]
    by_cases rem : 0 < lower 765 698 v
    · have := (ih pos.2 rem).1
      exact ⟨by omega, fun eq => by omega⟩
    have nil : v.sum = 0 → v = [] := by
      intro z
      cases v with
      | nil => rfl
      | cons d v =>
        have := pos.2 d (by simp)
        rw [List.sum_cons] at z
        omega
    refine ⟨by omega, fun eq => ?_⟩
    rw [nil (by omega),List.sum_nil,Nat.add_zero]
    exact ⟨rfl, by omega⟩

set_option maxHeartbeats 600000 in
/-- No bound on the number of costs or the number of partitions is needed. -/
theorem classify {h v : List Nat} (ph : ∀ a ∈ h, 0 < a) (pv : ∀ d ∈ v, 0 < d)
    (cost : h.sum+v.sum = 450) {i j b : Nat} (hit : Hit h v i j b) :
    i = 698 ∧ j = 312 ∧ b = 312 ∧
    ∃ a, 313 ≤ a ∧ a ≤ 382 ∧ h = [a] ∧ v = [450-a] := by
  rcases place (v := v) (by omega) hit.2.1 hit.2.2.2.2.2.1 with ⟨rfl,_⟩|tail
  case inr => exact False.elim (near_end cost hit tail)
  obtain ⟨hi,_,hb,_,_,_,free,dist⟩ := hit
  have wi := window cost hi
  have wb := window cost (show b ≤ 765 by omega)
  have imin : 698 ≤ i := by
    have range : 487069 ≤ i^2 := by rcases hb with rfl|rfl <;> omega
    by_cases small : i ≤ 697
    · have := Nat.pow_le_pow_left small 2
      omega
    omega
  have xi := offset_identity (k := 765) (h := h) (v := v) (by omega) hi
  have xb := offset_identity (k := 765) (h := h) (v := v) (by omega) (show b ≤ 765 by omega)
  have lb := (lower_zero 765 b v).mpr (by intro d hd; have := cost_le hd; omega)
  have ui := (upper_zero i h).mpr (by intro a ha; have := cost_le ha; omega)
  have same : i = 698 := by
    have range : i^2 ≤ 488594 := by rcases hb with rfl|rfl <;> omega
    by_cases large : 699 ≤ i
    · have := Nat.pow_le_pow_left large 2
      omega
    omega
  subst i
  have ep : b = 312 := by rcases hb with rfl|rfl <;> omega
  subst b
  have eq : upper 312 h + lower 765 698 v = 765 := by omega
  have odd := (corrections 698 (by decide) h v).2.2
  have lo : 0 < lower 765 698 v := by
    by_cases nz : lower 765 698 v = 0
    · have nz' := (lower_zero 765 698 v).mp nz
      have z : copies 765 697 v = 0 := none (by intro d hd; have := nz' d hd; omega)
      have bad := free 697 (by decide) (Or.inr rfl)
      rw [mult,z] at bad
      omega
    omega
  obtain ⟨h1,h2⟩ := horizontal h ph (by omega)
  obtain ⟨v1,v2⟩ := vertical v pv lo
  obtain ⟨heq,hle⟩ := h2 (by omega)
  obtain ⟨veq,vle⟩ := v2 (by omega)
  exact ⟨rfl,rfl,rfl,h.sum,hle,by omega,heq,by rw [show 450-h.sum = v.sum by omega]; exact veq⟩

/-- Every one of the possible shapes misses the cutoff, including shifted arcs. -/
theorem short {h v : List Nat} (ph : ∀ a ∈ h, 0 < a) (pv : ∀ d ∈ v, 0 < d)
    (cost : h.sum+v.sum = 450) {i j b : Nat} (hit : Hit h v i j b)
    {l u : Nat} (arc : Arc 765 h v l u) : u+1-l ≤ 382 := by
  obtain ⟨_,_,_,a,lo,hi,rfl,rfl⟩ := classify ph pv cost hit
  have run := (arc_iff (by omega)).mp arc
  have := single_breaks (by omega) run
  have := run.2.1
  omega

def dist (x y : Nat) := max x y - min x y

def widthGap (h : List Nat) (j : Nat) := size 765 h j - size 765 h (j+1)

private theorem jump_count (h : List Nat) (j : Nat) :
    jump j h + (2*j+1)*raises (j+1) h = (2*j+1)*raises j h ∧
    jump j h ≤ 2*h.sum ∧ raises (j+1) h ≤ raises j h := by
  induction h with
  | nil => simp [jump, raises]
  | cons a h ih =>
    simp only [jump,raises,Nat.mul_add,List.sum_cons]
    split <;> split <;> split <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega

private theorem step {h v : List Nat} (cost : h.sum+v.sum = 450)
    {j : Nat} (hj : j < 765) :
    gap 765 h v j = widthGap h j * mult v j ∧
    0 < gap 765 h v j ∧ gap 765 h v j < 3125 := by
  have count := Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0 < 765-j by omega)) (weight hj v)
  obtain ⟨eq,cap,mono'⟩ := jump_count h j
  unfold gap widthGap size mult
  refine ⟨?_,by omega,by omega⟩
  by_cases big : h.sum ≤ j
  · have zero : raises j h = 0 ∧ raises (j+1) h = 0 := by
      clear eq cap mono' cost
      induction h with
      | nil => simp [raises]
      | cons a h ih =>
        rw [List.sum_cons] at big
        obtain ⟨u,w⟩ := ih (by omega)
        simp [raises,u,w,show ¬ j < a by omega,show ¬ j+1 < a by omega]
    simp only [zero.1,zero.2,Nat.add_zero,show 765-j-(765-(j+1)) = 1 by omega,Nat.one_mul]
    rw [zero.1,zero.2,Nat.mul_zero] at eq
    omega
  have z : copies 765 j v = 0 := none (by intro d hd; have := cost_le hd; omega)
  have id : 765-j+raises j h-(765-(j+1)+raises (j+1) h) + raises (j+1) h =
      1+raises j h := by omega
  have aux := congrArg (fun n => (2*j+1)*n) id
  simp only [Nat.mul_add,Nat.mul_one] at aux
  rw [z,Nat.mul_zero,Nat.add_zero,Nat.add_zero,Nat.mul_comm _ (2*j+1)]
  omega

private theorem falls {h v : List Nat} (cost : h.sum+v.sum = 450)
    {i b : Nat} (lt : i < b) (le : b ≤ 765) :
    offset 765 h v b < offset 765 h v i := by
  induction b with
  | zero => omega
  | succ b ih =>
    have eq := offset_gap (k := 765) (h := h) (v := v) (by omega) (show b < 765 by omega)
    have := (step cost (show b < 765 by omega)).2.1
    by_cases last : i = b
    · subst i; omega
    have := ih (by omega) (by omega)
    omega

private theorem distance_bound {x y m : Nat} (diff : x ≠ y) (lo : x ≤ 586125) (hi : y ≤ 586125)
    (div : 5^m ∣ dist x y) : m ≤ 8 ∧ (m = 8 → x = y + 390625 ∨ y = x + 390625) := by
  have pos : 0 < dist x y := by unfold dist; omega
  have top : dist x y ≤ 586125 := by unfold dist; omega
  constructor
  · by_cases large : 9 ≤ m
    · have le := Nat.le_of_dvd pos (Nat.dvd_trans (Nat.pow_dvd_pow 5 large) div)
      omega
    omega
  · rintro rfl
    obtain ⟨q,eq⟩ := div
    have : q = 1 := by omega
    unfold dist at eq
    omega

private theorem cancel {g c : Nat} (unit : g%5 ≠ 0) (dv : 5^4 ∣ g*c) : c%625 = 0 := by
  have cop : Nat.Coprime 5 g := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec]
    have : g%5 = 1 ∨ g%5 = 2 ∨ g%5 = 3 ∨ g%5 = 4 := by omega
    rcases this with e|e|e|e <;> rw [e] <;> decide
  exact Nat.mod_eq_zero_of_dvd ((cop.pow_left 4).dvd_of_dvd_mul_left dv)

set_option maxHeartbeats 500000 in
/-- Let m,n be the valuations of the two distances, G the valuation of the
    size gap, and A the saving at the remote index. Even lower bounds on
    the distances' valuations and the zero tests for the penalties suffice. -/
theorem score_bound {h v : List Nat} (ph : ∀ a ∈ h, 0 < a) (pv : ∀ d ∈ v, 0 < d)
    (cost : h.sum+v.sum = 450) {i j m n G A : Nat} (hi : i ≤ 765) (hj : j < 765)
    (far : i < j ∨ j+1 < i)
    (left : 5^m ∣ dist (offset 765 h v i) (offset 765 h v j))
    (right : 5^n ∣ dist (offset 765 h v i) (offset 765 h v (j+1)))
    (g : G = 0 → widthGap h j % 5 ≠ 0) (a : A = 0 → Free v i) :
    m+n ≤ 12+G+A ∧ (12+G+A ≤ m+n →
      ∀ l u, Arc 765 h v l u → u+1-l ≤ 382) := by
  obtain ⟨factor,pos,top⟩ := step cost hj
  have eq := offset_gap (k := 765) (h := h) (v := v) (by omega) hj
  have sides : offset 765 h v i > offset 765 h v j ∨
      offset 765 h v i < offset 765 h v (j+1) := by
    rcases far with lt|lt
    · exact Or.inl (falls cost lt (by omega))
    · exact Or.inr (falls cost lt hi)
  have wi := window cost hi
  have wj := window cost (Nat.le_of_lt hj)
  have wk := window cost (show j+1 ≤ 765 by omega)
  obtain ⟨ml,me⟩ := distance_bound (by omega) (by omega) (by omega) left
  obtain ⟨nl,ne⟩ := distance_bound (by omega) (by omega) (by omega) right
  have cast {x y z : Nat} (dv : x ∣ y) (id : y = z) : x ∣ z := id ▸ dv
  have gapDiv (r : Nat) (rm : r ≤ m) (rn : r ≤ n) : 5^r ∣ gap 765 h v j := by
    have l := Nat.dvd_trans (Nat.pow_dvd_pow 5 rm) left
    have t := Nat.dvd_trans (Nat.pow_dvd_pow 5 rn) right
    rcases sides with lt|lt
    · have sub := Nat.dvd_sub t l
      unfold dist at sub
      apply cast sub
      omega
    · have sub := Nat.dvd_sub l t
      unfold dist at sub
      apply cast sub
      omega
  have sm : m ≤ 4 ∨ n ≤ 4 := by
    by_cases both : 5 ≤ m ∧ 5 ≤ n
    · have := Nat.le_of_dvd pos (gapDiv 5 both.1 both.2)
      omega
    omega
  refine ⟨by omega, fun high l u arc => ?_⟩
  have d := gapDiv 4 (by omega) (by omega)
  rw [factor] at d
  have cm := cancel (g (by omega)) d
  have ok := a (by omega)
  by_cases hit : m = 8
  · exact short ph pv cost (i := i) (j := j) (b := j)
      ⟨hi,hj,Or.inl rfl,by omega,by omega,cm,ok,me hit⟩ arc
  exact short ph pv cost (i := i) (j := j) (b := j+1)
    ⟨hi,hj,Or.inr rfl,by omega,by omega,cm,ok,ne (by omega)⟩ arc

/-- The same three offsets persist on both sides of the cutoff. -/
theorem positions {a : Nat} (lo : 314 ≤ a) (hi : a ≤ 383) :
    offset 765 [a] [450-a] 312 = 488780 ∧
    offset 765 [a] [450-a] 313 = 488155 ∧
    offset 765 [a] [450-a] 698 = 98155 := by
  have cost : [a].sum + [450-a].sum ≤ 765 := by simp; omega
  have x := offset_identity cost (show 312 ≤ 765 by decide)
  have y := offset_identity cost (show 313 ≤ 765 by decide)
  have z := offset_identity cost (show 698 ≤ 765 by decide)
  simp only [upper,lower,List.sum_cons,List.sum_nil,ite_eq_left (show 312 < a by omega),
    ite_eq_left (show 313 < a by omega),ite_eq_right (show ¬ 698 < a by omega)] at x y z
  omega

theorem all_hits {a : Nat} (lo : 313 ≤ a) (hi : a ≤ 382) :
    Hit [a] [450-a] 698 312 312 := by
  have cost : [a].sum + [450-a].sum ≤ 765 := by simp; omega
  have x := offset_identity cost (show 312 ≤ 765 by decide)
  have z := offset_identity cost (show 698 ≤ 765 by decide)
  simp only [upper,lower,List.sum_cons,List.sum_nil,ite_eq_left (show 312 < a by omega),
    ite_eq_right (show ¬ 698 < a by omega)] at x z
  refine ⟨by decide,by decide,Or.inl rfl,by decide,by decide,?_,?_,Or.inr (by omega)⟩
  · simp [mult,copies,show ¬ 765 ≤ 312+(450-a) by omega]
  · intro j _ hj
    simp only [mult,copies,ite_eq_left (show 765 ≤ j+(450-a) by omega)]
    omega

theorem first_arc {a : Nat} (lo : 313 ≤ a) (hi : a ≤ 383) :
    Arc 765 [a] [450-a] 0 (a-1) := by
  have cost : [a].sum + [450-a].sum ≤ 765 := by simp; omega
  apply (arc_iff cost).mpr
  refine ⟨by omega,by omega,0,?_⟩
  intro i _ hi'
  simp [gap,jump,copies,show a ≠ i+1 by omega,show ¬ 765 ≤ i+(450-a) by omega]

/-- The two actual lists have the same budget and the same distances.
    Only the first list has no factor of five at either neighbouring step. -/
theorem boundary :
    (rows 765 [382] [68]).sum = 293445 ∧ (rows 765 [383] [67]).sum = 293445 ∧
    Arc 765 [382] [68] 0 381 ∧ (∀ l u, Arc 765 [382] [68] l u → u+1-l ≤ 382) ∧
    Arc 765 [383] [67] 0 382 ∧
    mult [68] 697 = 1397 ∧ mult [67] 697 = 1395 ∧
    mult [68] 698 = 1399 ∧ mult [67] 698 = 1399 ∧
    widthGap [382] 312 = 1 ∧ widthGap [383] 312 = 1 ∧
    5^8 ∣ 488780-98155 ∧ ¬ 5^9 ∣ 488780-98155 ∧
    5^4 ∣ 488155-98155 ∧ ¬ 5^5 ∣ 488155-98155 := by
  have x := budget (k := 765) (h := [382]) (v := [68]) (by decide)
  have y := budget (k := 765) (h := [383]) (v := [67]) (by decide)
  simp only [List.sum_cons,List.sum_nil] at x y
  refine ⟨by omega,by omega,first_arc (a := 382) (by decide) (by decide),?_,
    first_arc (a := 383) (by decide) (by decide),by decide⟩
  intro l u arc
  exact short (h := [382]) (v := [68]) (by simp) (by simp) (by decide)
    (all_hits (a := 382) (by decide) (by decide)) arc

end PrimeGeometry.Squares.Cutoff
