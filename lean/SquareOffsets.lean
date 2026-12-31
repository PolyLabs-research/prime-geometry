import SquareRun

/-!
# From cost lists to the offsets of the partition

Take the k distinct sizes, each once, plus the extra copies v.
A zero in v is harmless, contributing nothing to any sum.
-/

namespace PrimeGeometry.Squares

def raises (i : Nat) : List Nat → Nat
  | [] => 0
  | a :: h => (if i < a then 1 else 0) + raises i h

def size (k : Nat) (h : List Nat) (i : Nat) := k-i + raises i h

def rows (k : Nat) (h v : List Nat) :=
  ((List.range k).map (size k h)) ++ v

def offset (k : Nat) (h v : List Nat) (i : Nat) :=
  2*((rows k h v).map (fun x => min x (size k h i))).sum - size k h i

private theorem raises_zero {i : Nat} {h : List Nat} (le : h.sum ≤ i) :
    raises i h = 0 := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    rw [List.sum_cons] at le
    simp [raises, show ¬ i < a by omega, ih (by omega)]

private theorem decreasing {i j : Nat} (le : i ≤ j) (h : List Nat) :
    raises j h ≤ raises i h := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons a h ih => simp only [raises]; grind

theorem distinct_sizes {k i j : Nat} (h : List Nat) (lt : i < j) (hj : j ≤ k) :
    size k h j < size k h i := by
  have := decreasing (Nat.le_of_lt lt) h
  unfold size
  omega

theorem extra_size {k : Nat} {h v : List Nat} (cost : h.sum+v.sum ≤ k) {d : Nat}
    (mem : d ∈ v) : size k h (k-d) = d := by
  have := cost_le mem
  rw [size, raises_zero (by omega)]
  omega

private theorem sum_add (xs : List Nat) (f g : Nat → Nat) :
    (xs.map (fun j => f j + g j)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem prefix_sum (a k i : Nat) :
    ((List.range k).map (fun j => if max i j < a then 1 else 0)).sum =
    if i < a then min a k else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    grind

private theorem raise_total (k i : Nat) (h : List Nat) (hh : h.sum ≤ k) :
    2*((List.range k).map (fun j => raises (max i j) h)).sum =
    upper i h + raises i h := by
  induction h with
  | nil =>
    have zero : ∀ xs : List Nat, (xs.map (fun _ => (0 : Nat))).sum = 0 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a xs ih => simp [ih]
    simp [raises,upper,zero]
  | cons a h ih =>
    rw [List.sum_cons] at hh
    have old := ih (by omega)
    simp only [raises,upper]
    rw [sum_add _ (fun j => if max i j < a then 1 else 0) (fun j => raises (max i j) h),
        prefix_sum]
    split <;> omega

private theorem base_total (k i : Nat) (hi : i ≤ k) :
    2*((List.range k).map (fun j => k-max i j)).sum + i^2 = k^2+(k-i) := by
  induction k generalizing i with
  | zero => simp [show i = 0 by omega]
  | succ k ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    have sq : (k+1)^2 = k^2+2*k+1 := by grind
    cases i with
    | zero =>
      have prev := ih 0 (by omega)
      simp [Function.comp_def] at prev ⊢
      omega
    | succ i =>
      have prev := ih i (by omega)
      have sqi : (i+1)^2 = i^2+2*i+1 := by grind
      have eq : (fun j => k+1-max (i+1) j) ∘ Nat.succ = (fun j => k-max i j) := by
        funext j
        simp only [Function.comp_apply]
        omega
      rw [eq]
      omega

private theorem cap_same (k : Nat) (h : List Nat) (i j : Nat) :
    min (size k h j) (size k h i) = size k h (max i j) := by
  by_cases le : i ≤ j
  · have := decreasing le h
    rw [Nat.max_eq_right le]
    unfold size
    omega
  · have := decreasing (show j ≤ i by omega) h
    rw [Nat.max_eq_left (by omega)]
    unfold size
    omega

private theorem extra_total {k i : Nat} {h v : List Nat}
    (cost : h.sum+v.sum ≤ k) (hi : i ≤ k) :
    2*(v.map (fun x => min x (size k h i))).sum + lower k i v = 2*v.sum := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [List.sum_cons] at cost
    have old := ih (by omega)
    have eq : min d (size k h i) = min d (k-i) := by
      unfold size
      by_cases le : h.sum ≤ i
      · rw [raises_zero le, Nat.add_zero]
      · omega
    rw [List.map_cons,List.sum_cons,eq,lower,List.sum_cons]
    omega

/-- The exact two boundary corrections for the usual sum-of-minima formula. -/
theorem offset_identity {k i : Nat} {h v : List Nat}
    (cost : h.sum+v.sum ≤ k) (hi : i ≤ k) :
    offset k h v i + i^2 + lower k i v = k^2 + 2*v.sum + upper i h := by
  have hb := base_total k i hi
  have hr := raise_total k i h (by omega)
  have he := extra_total cost hi
  have eq : (fun x => min x (size k h i)) ∘ (size k h) = (fun j => size k h (max i j)) :=
    funext (cap_same k h i)
  rw [offset,rows,List.map_append,List.sum_append,List.map_map,eq]
  simp only [size] at he ⊢
  rw [sum_add _ (fun j => k-max i j) (fun j => raises (max i j) h)]
  have le : i^2 ≤ k^2 := Nat.pow_le_pow_left hi 2
  omega

theorem offset_aligned {k i : Nat} {h v : List Nat}
    (cost : h.sum+v.sum ≤ k) (hi : i ≤ k) :
    offset k h v i + i^2 = k^2 + 2*v.sum ↔ aligned k h v i := by
  have := offset_identity cost hi
  unfold aligned
  omega

theorem offset_gap {k i : Nat} {h v : List Nat}
    (cost : h.sum+v.sum ≤ k) (hi : i < k) :
    offset k h v i = gap k h v i + offset k h v (i+1) := by
  have a := offset_identity cost (Nat.le_of_lt hi)
  have b := offset_identity cost (show i+1 ≤ k by omega)
  have c := gap_eq k i h v
  omega

/-- The cost lists add exactly their total to the triangular budget. -/
theorem budget {k : Nat} {h v : List Nat} (cost : h.sum+v.sum ≤ k) :
    2*(rows k h v).sum = k*(k+1)+2*(h.sum+v.sum) := by
  have hb := base_total k 0 (by omega)
  have hr := raise_total k 0 h (by omega)
  have eq : upper 0 h + raises 0 h = 2*h.sum := by
    clear hr
    induction h with
    | nil => rfl
    | cons a h ih =>
      rw [List.sum_cons] at cost
      have prev := ih (by omega)
      rw [upper,raises,List.sum_cons]
      split <;> omega
  simp only [Nat.zero_max, Nat.sub_zero] at hb hr
  rw [rows,List.sum_append]
  unfold size
  rw [sum_add _ (fun i => k-i) (fun i => raises i h)]
  have id : k*(k+1) = k^2+k := by grind
  omega

/-- An actual square arc of offsets, including both endpoints. -/
def Arc (k : Nat) (h v : List Nat) (l u : Nat) : Prop :=
  l ≤ u ∧ u ≤ k ∧ ∃ s B : Nat, ∀ i, l ≤ i → i ≤ u →
    offset k h v i + (i+s)^2 = B

theorem arc_iff {k l u : Nat} {h v : List Nat} (cost : h.sum+v.sum ≤ k) :
    Arc k h v l u ↔ Run k h v l u := by
  have sq : ∀ i s : Nat, (i+1+s)^2 = (i+s)^2+2*(i+s)+1 := by
    intro i s
    grind
  constructor
  · rintro ⟨le,fit,s,B,all⟩
    refine ⟨le,fit,s,?_⟩
    intro i lo hi
    have a := all i lo (by omega)
    have b := all (i+1) (by omega) (by omega)
    have c := offset_gap cost (show i < k by omega)
    rw [sq] at b
    omega
  · rintro ⟨le,fit,s,all⟩
    refine ⟨le,fit,s,offset k h v l + (l+s)^2,?_⟩
    intro i lo hi
    induction i with
    | zero => rw [show l = 0 by omega]
    | succ i ih =>
      by_cases eq : l = i+1
      · rw [eq]
      · have a := ih (by omega) (by omega)
        have b := all i (by omega) (by omega)
        have c := offset_gap cost (show i < k by omega)
        rw [sq]
        omega

theorem longest_guarantee {k r : Nat} (hk : r ≤ k) :
    (∀ h v : List Nat, h.sum+v.sum = r →
        ∃ l u, Arc k h v l u ∧ limit k r ≤ u+1-l) ∧
    (∃ h v : List Nat, h.sum+v.sum = r ∧
        ∀ l u, Arc k h v l u → u+1-l ≤ limit k r) := by
  constructor
  · intro h v cost
    obtain ⟨l,u,run,le⟩ := guaranteed hk h v cost
    exact ⟨l,u,(arc_iff (by omega)).mpr run,le⟩
  · obtain ⟨h,v,cost,bound⟩ := sharp hk
    exact ⟨h,v,cost,fun l u arc => bound l u ((arc_iff (by omega)).mp arc)⟩

end PrimeGeometry.Squares
