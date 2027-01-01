import SquareOffsets

/-!
# Why three types lose the twelfth power of three at budgets 2993–3002

At height 76 a score of 12 forces the last step to have length 243.
The remote offset is 2187, at index 61. The two incident multipliers
then force at least four distinct types. See TYPES.md for periods.
-/
namespace PrimeGeometry.Squares.ThreeTypes

def types (h v : List Nat) := h.eraseDups.length + v.eraseDups.length
def mult (v : List Nat) (j : Nat) := 2*j+1+2*copies 76 j v
def sizeGap (h : List Nat) (j : Nat) := size 76 h j - size 76 h (j+1)
def free (v : List Nat) (i : Nat) :=
  ∀ z, z < 76 → (i = z ∨ i = z+1) → mult v z % 3 ≠ 0
def dist (x y : Nat) := max x y - min x y

private theorem weight {j : Nat} (hj : j < 76) (v : List Nat) :
    (76-j) * copies 76 j v ≤ v.sum := by
  induction v with
  | nil => simp [copies]
  | cons d v ih =>
    simp only [List.sum_cons,copies,Nat.mul_add]
    split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

private theorem small {j : Nat} {v : List Nat} (cost : j+v.sum < 76) :
    copies 76 j v = 0 := by
  have cap := weight (j := j) (by omega) v
  by_cases nz : 0 < copies 76 j v
  · have := Nat.le_mul_of_pos_right (76-j) nz
    omega
  omega

private theorem jumps (h : List Nat) (j : Nat) :
    jump j h + (2*j+1)*raises (j+1) h = (2*j+1)*raises j h ∧
    jump j h ≤ 2*h.sum ∧ raises (j+1) h ≤ raises j h := by
  induction h with
  | nil => simp [jump, raises]
  | cons a h ih =>
    simp only [jump,raises,Nat.mul_add,List.sum_cons]
    split <;> split <;> split <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega

private theorem step {h v : List Nat} (cost : h.sum+v.sum ≤ 76)
    {j : Nat} (hj : j < 76) :
    gap 76 h v j = sizeGap h j * mult v j ∧
    0 < gap 76 h v j ∧ gap 76 h v j ≤ 303 := by
  have count := Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0 < 76-j by omega)) (weight hj v)
  obtain ⟨eq,cap,mono'⟩ := jumps h j
  have disjoint : copies 76 j v = 0 ∨ raises j h = raises (j+1) h := by
    by_cases big : j < h.sum
    · exact Or.inl (small (by omega))
    right
    clear eq cap mono' cost
    induction h with
    | nil => rfl
    | cons a h ih =>
      rw [List.sum_cons] at big
      simp [raises,show ¬ j < a by omega,show ¬ j+1 < a by omega,ih (by omega)]
  unfold gap sizeGap size mult
  refine ⟨?_,by omega,by omega⟩
  rcases disjoint with z|z
  · have id : 76-j+raises j h-(76-(j+1)+raises (j+1) h) + raises (j+1) h =
        1+raises j h := by omega
    have aux := congrArg (fun n => (2*j+1)*n) id
    simp only [Nat.mul_add,Nat.mul_one] at aux
    rw [z,Nat.mul_zero,Nat.add_zero,Nat.add_zero,Nat.mul_comm _ (2*j+1)]
    omega
  · rw [z] at eq
    rw [show 76-j+raises j h-(76-(j+1)+raises (j+1) h) = 1 by omega,Nat.one_mul]
    omega

private theorem falls {h v : List Nat} (cost : h.sum+v.sum ≤ 76)
    {i b : Nat} (lt : i < b) (le : b ≤ 76) :
    offset 76 h v b < offset 76 h v i := by
  induction b with
  | zero => omega
  | succ b ih =>
    have eq := offset_gap cost (show b < 76 by omega)
    have := (step cost (show b < 76 by omega)).2.1
    by_cases last : i = b
    · subst i; omega
    have := ih (by omega) (by omega)
    omega

private theorem window {h v : List Nat} (cost : h.sum+v.sum ≤ 76)
    {i : Nat} (hi : i ≤ 76) :
    5776 ≤ offset 76 h v i + i^2 ∧ offset 76 h v i + i^2 ≤ 5928 := by
  have eq := offset_identity cost hi
  have u : upper i h ≤ 2*h.sum := by
    clear eq cost
    induction h with
    | nil => simp [upper]
    | cons a h ih => simp only [List.sum_cons,upper]; split <;> omega
  have l : lower 76 i v ≤ 2*v.sum := by
    clear eq cost
    induction v with
    | nil => simp [lower]
    | cons d v ih => simp only [List.sum_cons,lower]; omega
  omega

private theorem last_step {h v : List Nat} (cost : h.sum+v.sum ≤ 76)
    {j : Nat} (hj : j < 76)
    (unit : sizeGap h j % 3 ≠ 0) (dv : 3^5 ∣ gap 76 h v j) :
    j = 75 ∧ copies 76 75 v = 46 := by
  obtain ⟨eq,_,_⟩ := step cost hj
  have cop : Nat.Coprime 3 (sizeGap h j) := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec]
    have : sizeGap h j % 3 = 1 ∨ sizeGap h j % 3 = 2 := by omega
    rcases this with e|e <;> rw [e] <;> decide
  rw [eq] at dv
  have d := (cop.pow_left 5).dvd_of_dvd_mul_left dv
  have cap := weight hj v
  have count := Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0 < 76-j by omega)) cap
  obtain ⟨q,hq⟩ := d
  unfold mult at hq
  have : q = 1 := by omega
  subst q
  have many : 46 ≤ copies 76 j v := by omega
  have := Nat.mul_le_mul_left (76-j) many
  have endj : j = 75 := by omega
  subst j
  omega

def clipped (i : Nat) (v : List Nat) := (v.map (min (76-i))).sum

private theorem clipping {i : Nat} (hi : i ≤ 76) (v : List Nat) :
    lower 76 i v + 2*clipped i v = 2*v.sum := by
  unfold clipped
  induction v with
  | nil => rfl
  | cons d v ih => simp only [List.map_cons,List.sum_cons,lower]; omega

private theorem repeats (v : List Nat) (pos : ∀ d ∈ v, 0 < d) :
    copies 76 75 v = v.length ∧
    (∀ i, i < 76 → v.length ≤ clipped i v) ∧
    v.length + 14*copies 76 61 v ≤ clipped 61 v ∧
    copies 76 60 v ≤ copies 76 61 v := by
  unfold clipped
  induction v with
  | nil => simp [copies]
  | cons d v ih =>
    rw [List.forall_mem_cons] at pos
    obtain ⟨n,lo,lb,le⟩ := ih pos.2
    simp only [List.length_cons,List.map_cons,List.sum_cons,copies]
    refine ⟨?_,?_,?_,?_⟩
    · split <;> omega
    · intro i hi
      have := lo i hi
      omega
    · split <;> omega
    · split <;> split <;> omega

private theorem no_big (v : List Nat) (c : copies 76 60 v = 0) :
    clipped 61 v = v.sum := by
  unfold clipped
  induction v with
  | nil => rfl
  | cons d v ih =>
    simp only [copies] at c
    simp only [List.map_cons,List.sum_cons]
    split at c
    · omega
    rw [ih (by omega)]
    omega

/-- The only surviving square, allowing the whole range of surpluses. -/
private theorem square {i x : Nat} (range : 5868 ≤ x+i^2 ∧ x+i^2 ≤ 5928)
    (even : (x+i^2)%2 = 0)
    (possible : x = 2187 ∨ x = 2430 ∨ x = 4374 ∨ x = 4617) :
    i = 61 ∧ x = 2187 := by
  rcases possible with e|e|e|e
  · by_cases lo : i ≤ 60
    · have := Nat.pow_le_pow_left lo 2
      omega
    by_cases hi : 62 ≤ i
    · have := Nat.pow_le_pow_left hi 2
      omega
    omega
  · by_cases lo : i ≤ 58
    · have := Nat.pow_le_pow_left lo 2
      omega
    by_cases hi : 60 ≤ i
    · have := Nat.pow_le_pow_left hi 2
      omega
    rw [show i = 59 by omega] at even
    omega
  · by_cases lo : i ≤ 38
    · have := Nat.pow_le_pow_left lo 2
      omega
    by_cases hi : 40 ≤ i
    · have := Nat.pow_le_pow_left hi 2
      omega
    rw [show i = 39 by omega] at even
    omega
  · by_cases lo : i ≤ 35
    · have := Nat.pow_le_pow_left lo 2
      omega
    by_cases hi : 37 ≤ i
    · have := Nat.pow_le_pow_left hi 2
      omega
    rw [show i = 36 by omega] at even
    omega

private theorem cost_types {h v : List Nat} (pos : ∀ d ∈ v, 0 < d)
    (len : v.length = 46) (hv : 0 < h.sum) (sum : v.sum = 66)
    (one : copies 76 61 v = 1) (none : copies 76 60 v = 0) :
    4 ≤ types h v := by
  have exists15 : 15 ∈ v := by
    by_cases yes : 15 ∈ v
    · exact yes
    have all (w : List Nat) (missing : 15 ∉ w) : copies 76 61 w = copies 76 60 w := by
      induction w with
      | nil => rfl
      | cons d w ih =>
        simp only [List.mem_cons,not_or] at missing
        rw [copies,copies,ih missing.2]
        split <;> split <;> omega
    have := all v yes
    omega
  have exists1 : 1 ∈ v := by
    by_cases yes : 1 ∈ v
    · exact yes
    have all (w : List Nat) (lo : ∀ d ∈ w, 0 < d) (missing : 1 ∉ w) : 2*w.length ≤ w.sum := by
      induction w with
      | nil => simp
      | cons d w ih =>
        simp only [List.mem_cons,not_or] at missing
        rw [List.forall_mem_cons] at lo
        have := ih lo.2 missing.2
        rw [List.sum_cons,List.length_cons]
        omega
    have := all v pos yes
    omega
  have mid : ∃ d ∈ v, d ≠ 1 ∧ d ≠ 15 := by
    apply Classical.byContradiction
    intro no
    have all (w : List Nat) (only : ∀ d ∈ w, d = 1 ∨ d = 15) :
        w.sum = w.length + 14*copies 76 61 w := by
      induction w with
      | nil => rfl
      | cons d w ih =>
        rw [List.forall_mem_cons] at only
        have := ih only.2
        rw [List.sum_cons,List.length_cons,copies]
        split <;> omega
    have := all v (by
      intro d hd
      by_cases a : d = 1
      · exact Or.inl a
      by_cases b : d = 15
      · exact Or.inr b
      exact False.elim (no ⟨d,hd,a,b⟩))
    omega
  obtain ⟨d,hd,d1,d15⟩ := mid
  have hm : 1 ≤ h.eraseDups.length := by
    cases h with
    | nil => simp at hv
    | cons a h =>
      have mem : a ∈ (a::h).eraseDups := List.mem_eraseDups.mpr (by simp)
      exact List.length_pos_of_mem mem
  have three (w : List Nat) (a : 1 ∈ w) (b : 15 ∈ w) (c : d ∈ w) : 3 ≤ w.length := by
    match w with
    | [] | [_] | [_,_] => simp at a b c <;> omega
    | _::_::_::_ => simp
  have := three v.eraseDups (List.mem_eraseDups.mpr exists1) (List.mem_eraseDups.mpr exists15)
    (List.mem_eraseDups.mpr hd)
  unfold types
  omega

private theorem distance_bound {x y m : Nat} (diff : x ≠ y) (lo : x ≤ 5928) (hi : y ≤ 5928)
    (dv : 3^m ∣ dist x y) : m ≤ 7 ∧ (m = 7 → dist x y = 2187 ∨ dist x y = 4374) := by
  have pos : 0 < dist x y := by unfold dist; omega
  have top : dist x y ≤ 5928 := by unfold dist; omega
  constructor
  · by_cases large : 8 ≤ m
    · have le := Nat.le_of_dvd pos (Nat.dvd_trans (Nat.pow_dvd_pow 3 large) dv)
      omega
    omega
  · rintro rfl
    obtain ⟨q,eq⟩ := dv
    have : q = 1 ∨ q = 2 := by omega
    omega

private theorem bottom (h v : List Nat) (cost : h.sum+v.sum ≤ 76) :
    offset 76 h v 76 = 0 := by
  have eq := offset_identity cost (show 76 ≤ 76 by decide)
  have u := (upper_zero 76 h).mpr (by intro a ha; have := cost_le ha; omega)
  have l := clipping (show 76 ≤ 76 by decide) v
  have z : clipped 76 v = 0 := by
    clear cost eq l
    unfold clipped
    induction v with
    | nil => rfl
    | cons d v ih => rw [List.map_cons,List.sum_cons,ih]; omega
  omega

set_option maxHeartbeats 900000 in
/-- Every score is at most 12. Equality forces a specific triple,
    exactly 46 repeat costs summing to 66, and at least four cost types.
    Only divisibility and the zero tests on the two penalties are needed. -/
theorem force_four {h v : List Nat} (pv : ∀ d ∈ v, 0 < d)
    (lo : 67 ≤ h.sum+v.sum) (cost : h.sum+v.sum ≤ 76)
    {i j m n G A : Nat} (hi : i ≤ 76) (hj : j < 76) (far : i < j ∨ j+1 < i)
    (left : 3^m ∣ dist (offset 76 h v i) (offset 76 h v j))
    (right : 3^n ∣ dist (offset 76 h v i) (offset 76 h v (j+1)))
    (g : G = 0 → sizeGap h j % 3 ≠ 0) (a : A = 0 → free v i) :
    m+n ≤ 12+G+A ∧ (12+G+A ≤ m+n →
      i = 61 ∧ j = 75 ∧ offset 76 h v i = 2187 ∧
      v.length = 46 ∧ v.sum = 66 ∧ 4 ≤ types h v) := by
  obtain ⟨_,pos,top⟩ := step cost hj
  have eq := offset_gap cost hj
  have sides : offset 76 h v i > offset 76 h v j ∨
      offset 76 h v i < offset 76 h v (j+1) := by
    rcases far with lt|lt
    · exact Or.inl (falls cost lt (by omega))
    · exact Or.inr (falls cost lt hi)
  have wi := window cost hi
  have wj := window cost (Nat.le_of_lt hj)
  have wk := window cost (show j+1 ≤ 76 by omega)
  obtain ⟨ml,me⟩ := distance_bound (by omega) (by omega) (by omega) left
  obtain ⟨nl,ne⟩ := distance_bound (by omega) (by omega) (by omega) right
  have cast {x y z : Nat} (dv : x ∣ y) (id : y = z) : x ∣ z := id ▸ dv
  have both (r : Nat) (rm : r ≤ m) (rn : r ≤ n) : 3^r ∣ gap 76 h v j := by
    have l := Nat.dvd_trans (Nat.pow_dvd_pow 3 rm) left
    have t := Nat.dvd_trans (Nat.pow_dvd_pow 3 rn) right
    rcases sides with lt|lt
    · have sub := Nat.dvd_sub t l
      unfold dist at sub
      apply cast sub
      omega
    · have sub := Nat.dvd_sub l t
      unfold dist at sub
      apply cast sub
      omega
  have sm : m ≤ 5 ∨ n ≤ 5 := by
    by_cases big : 6 ≤ m ∧ 6 ≤ n
    · have := Nat.le_of_dvd pos (both 6 big.1 big.2)
      omega
    omega
  refine ⟨by omega, fun high => ?_⟩
  have dv := both 5 (by omega) (by omega)
  obtain ⟨rfl,count⟩ := last_step cost hj (g (by omega)) dv
  have last := bottom h v cost
  have exactGap : gap 76 h v 75 = 243 := by
    obtain ⟨q,dq⟩ := dv
    omega
  have prev : offset 76 h v 75 = 243 := by
    rw [eq, exactGap, show 75+1 = 76 by decide, last]
  have possible : offset 76 h v i = 2187 ∨ offset 76 h v i = 2430 ∨
      offset 76 h v i = 4374 ∨ offset 76 h v i = 4617 := by
    by_cases big : m = 7
    · have := me big
      unfold dist at this
      omega
    have := ne (by omega)
    unfold dist at this
    omega
  obtain ⟨len,minimum,cap,mono⟩ := repeats v pv
  have tot := weight (show 75 < 76 by decide) v
  have lowerI : 35 ≤ i := by
    by_cases small : i ≤ 34
    · have := Nat.pow_le_pow_left small 2
      omega
    omega
  have u := (upper_zero i h).mpr (by intro b hb; have := cost_le hb; omega)
  have xi := offset_identity cost hi
  have lowerI' := minimum i (by omega)
  have cut := clipping hi v
  obtain ⟨rfl,centre⟩ := square (i := i) (x := offset 76 h v i) (by omega) (by omega) possible
  have ok := a (by omega)
  have c1 := ok 61 (by decide) (Or.inl rfl)
  have c0 := ok 60 (by decide) (Or.inr rfl)
  unfold mult at c1 c0
  have one : copies 76 61 v = 1 := by omega
  have none : copies 76 60 v = 0 := by omega
  have sum := no_big v none
  exact ⟨rfl,rfl,centre,by omega,by omega,cost_types pv (by omega) (by omega) (by omega) one none⟩

def sample (d : Nat) := d :: (List.replicate 6 2 ++ List.replicate 39 1)

private theorem at_index {h v : List Nat} {i x : Nat}
    (cost : h.sum+v.sum ≤ 76) (hi : i ≤ 76)
    (eq : x + i^2 + lower 76 i v = 76^2 + 2*v.sum + upper i h) :
    offset 76 h v i = x := by
  have := offset_identity cost hi
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- Spend the extra unit in two ways at the first failure. -/
theorem witnesses :
    [1].sum + (sample 15).sum = 67 ∧ (sample 16).sum = 67 ∧
    types [1] (sample 15) = 4 ∧ types [] (sample 16) = 3 ∧
    sizeGap [1] 75 = 1 ∧ sizeGap [] 75 = 1 ∧
    mult (sample 15) 60 = 121 ∧ mult (sample 16) 60 = 123 ∧
    mult (sample 15) 61 = 125 ∧ mult (sample 16) 61 = 125 ∧
    offset 76 [1] (sample 15) 61 = 2187 ∧ offset 76 [] (sample 16) 61 = 2187 ∧
    offset 76 [1] (sample 15) 75 = 243 ∧ offset 76 [] (sample 16) 75 = 243 ∧
    offset 76 [1] (sample 15) 76 = 0 ∧ offset 76 [] (sample 16) 76 = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact at_index (by decide) (by decide) (by decide)

end PrimeGeometry.Squares.ThreeTypes
