import DoubleRaise

/-!
# Two raises and two repeats

Canonical centres at 0 ≤ i < k, with each repeat boundary belonging
to the new shift. The target orders the raises from small to large
and the repeats from large to small. The rival lists are unrestricted.
-/

namespace PrimeGeometry.Squares.Paired

open DoubleRaise
open Mixed (M)

def C (k e : Nat) := (k+1)^2 + 2*e
def D (k : Nat) := (k+2)^2

private theorem quiet {k i : Nat} {h v : List Nat} (budget : h.sum+v.sum ≤ k)
    (active : 0 < copies k i v) : upper i h = 0 := by
  have exists_copy : ∃ d ∈ v, k ≤ i+d := by
    clear budget
    induction v with
    | nil => simp [copies] at active
    | cons d v ih =>
      by_cases ge : k ≤ i+d
      · exact ⟨d, by simp, ge⟩
      · simp only [copies, ite_eq_right ge, Nat.zero_add] at active
        obtain ⟨e, mem, le⟩ := ih active
        exact ⟨e, List.mem_cons_of_mem d mem, le⟩
  obtain ⟨d, mem, le⟩ := exists_copy
  have size := cost_le mem
  apply (upper_zero i h).mpr
  intro a ha
  have := cost_le ha
  omega

/-- A shifted centre determines both the number of active repeats
    and the total cost of all inactive repeats. -/
theorem shifted_iff {k i t s : Nat} {h v : List Nat}
    (budget : h.sum+v.sum ≤ k) (hi : i < k) (pos : 0 < t) (bound : s ≤ k) :
    centre k h v i = (k+t)^2 + 2*s ↔ copies k i v = t ∧ inactive k i v = s := by
  constructor
  · intro eq
    have band := centre_band budget (Nat.le_of_lt hi)
    have shift : copies k i v = t := by
      rcases Nat.lt_trichotomy (copies k i v) t with lt | same | gt
      · have := Nat.pow_le_pow_left (show k+copies k i v+1 ≤ k+t by omega) 2
        omega
      · exact same
      · have := Nat.pow_le_pow_left (show k+t+1 ≤ k+copies k i v by omega) 2
        have sq : (k+t+1)^2 = (k+t)^2 + 2*(k+t) + 1 := by grind
        omega
    have zero := quiet (i := i) budget (by omega)
    rw [centre_formula budget (Nat.le_of_lt hi), zero, shift] at eq
    exact ⟨shift, by omega⟩
  · rintro ⟨shift, rest⟩
    have zero := quiet (i := i) budget (by omega)
    rw [centre_formula budget (Nat.le_of_lt hi), zero, shift, rest, Nat.add_zero]

private theorem active_all {k i : Nat} {v : List Nat} (pos : ∀ d ∈ v, 0 < d) :
    inactive k i v = 0 ↔ ∀ d ∈ v, k ≤ i+d := by
  induction v with
  | nil => simp [inactive]
  | cons d v ih =>
    rw [List.forall_mem_cons] at pos
    have eq : (if k ≤ i+d then 0 else d) = 0 ↔ k ≤ i+d := by split <;> omega
    rw [inactive, Nat.add_eq_zero_iff, eq, ih pos.2, List.forall_mem_cons]

private theorem copies_all {k i : Nat} {v : List Nat} (active : ∀ d ∈ v, k ≤ i+d) :
    copies k i v = v.length := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [List.forall_mem_cons] at active
    rw [copies, ite_eq_left active.1, ih active.2, List.length_cons, Nat.add_comm]

/-- A pure square at any positive shift t requires exactly t repeats,
    all active at this position. -/
theorem square_iff {k i t : Nat} {h v : List Nat}
    (budget : h.sum+v.sum ≤ k) (hi : i < k) (pos : 0 < t) (pv : ∀ d ∈ v, 0 < d) :
    centre k h v i = (k+t)^2 ↔ v.length = t ∧ ∀ d ∈ v, k ≤ i+d := by
  have eq := shifted_iff budget hi pos (Nat.zero_le k)
  rw [Nat.mul_zero, Nat.add_zero, active_all pv] at eq
  rw [eq]
  constructor
  · rintro ⟨count, all⟩
    exact ⟨by rw [← copies_all all, count], all⟩
  · rintro ⟨length, all⟩
    exact ⟨by rw [copies_all all, length], all⟩

/-- D occurs exactly on the common active suffix of two repeats,
    with no other repeat present. -/
theorem last_iff {k i : Nat} {h v : List Nat}
    (budget : h.sum+v.sum ≤ k) (hi : i < k) (pv : ∀ d ∈ v, 0 < d) :
    centre k h v i = D k ↔ ∃ x y, v = [x,y] ∧ k ≤ i+x ∧ k ≤ i+y := by
  rw [D, square_iff budget hi (by decide : 0 < 2) pv]
  constructor
  · rintro ⟨length, all⟩
    cases v with
    | nil => simp at length
    | cons x v =>
      cases v with
      | nil => simp at length
      | cons y v =>
        have emp : v = [] := by simpa using length
        subst v
        exact ⟨x,y,rfl,all x (by simp),all y (by simp)⟩
  · rintro ⟨x,y,rfl,ax,ay⟩
    exact ⟨rfl, by simp [ax,ay]⟩

/-- The stretches have lengths a, b-a, k-d-b, d-e and e.
    The middle length is at least a+e. -/
theorem centres {k r a b d e i : Nat} (ha : 0 < a) (ab : a ≤ b)
    (he : 0 < e) (ed : e ≤ d) (cost : a+b+d+e = r) (fit : r ≤ k) (hi : i < k) :
    centre k [a,b] [d,e] i =
      if i < a then A k r else if i < b then B k r a
      else if i < k-d then M k (d+e) else if i < k-e then C k e else D k := by
  have budget : [a,b].sum+[d,e].sum ≤ k := by simp; omega
  by_cases lt : i < k-d
  · have nd : ¬ k ≤ i+d := by omega
    have ne : ¬ k ≤ i+e := by omega
    have eq := centre_formula budget (Nat.le_of_lt hi)
    rw [eq, A, B, M]
    simp only [copies, inactive, ite_eq_right nd, ite_eq_right ne, upper,
               ite_eq_left lt, Nat.add_zero]
    split <;> split <;> omega
  · have ad : k ≤ i+d := by omega
    simp only [ite_eq_right (show ¬ i < a by omega), ite_eq_right (show ¬ i < b by omega),
      ite_eq_right lt]
    split
    · have ne : ¬ k ≤ i+e := by omega
      apply (shifted_iff budget hi (by decide : 0 < 1) (show e ≤ k by omega)).mpr
      simp [copies, inactive, ad, ne]
    · apply (last_iff budget hi (by simp; omega)).mpr
      exact ⟨d,e,rfl,ad,by omega⟩

/-- C and D together recover the smaller repeat e, leaving only
    the size of the larger repeat to be determined. -/
theorem penultimate_last {k e i j : Nat} {h v : List Nat}
    (budget : h.sum+v.sum ≤ k) (pv : ∀ x ∈ v, 0 < x) (bound : e ≤ k)
    (hi : i < k) (hj : j < k) (pen : centre k h v i = C k e)
    (last : centre k h v j = D k) :
    i+e < k ∧ k ≤ j+e ∧ ∃ d, k ≤ i+d ∧ (v = [d,e] ∨ v = [e,d]) := by
  obtain ⟨count, rest⟩ := (shifted_iff budget hi (by decide : 0 < 1) bound).mp pen
  obtain ⟨x,y,rfl,ax,ay⟩ := (last_iff budget hj pv).mp last
  simp only [copies, inactive] at count rest
  by_cases gx : k ≤ i+x <;> by_cases gy : k ≤ i+y <;> simp [gx,gy] at count rest
  · exact ⟨by omega, by omega, x, gx, Or.inl (by rw [rest])⟩
  · exact ⟨by omega, by omega, y, gy, Or.inr (by rw [rest])⟩

/-- Identification from the five canonical centres. If a=b the B
    stretch is absent, so require A at a-1 or later. If e=d the C
    stretch is absent, so require D at k-e or earlier. -/
theorem identify {k r a b d e : Nat} {h v : List Nat}
    (ha : 0 < a) (ab : a ≤ b) (_he : 0 < e) (ed : e ≤ d)
    (total : a+b+d+e = r) (cost : h.sum+v.sum = r) (fit : r ≤ k)
    (ph : ∀ x ∈ h, 0 < x) (pv : ∀ x ∈ v, 0 < x)
    (first : ∃ i, i < k ∧ centre k h v i = A k r ∧ (a = b → a-1 ≤ i))
    (second : a < b → ∃ j, j < k ∧ centre k h v j = B k r a)
    (mid : ∃ l, l < k ∧ centre k h v l = M k (d+e))
    (pen : e < d → ∃ u, u < k ∧ centre k h v u = C k e)
    (last : ∃ w, w < k ∧ centre k h v w = D k ∧ (e = d → w ≤ k-e)) :
    (h = [a,b] ∨ h = [b,a]) ∧ (v = [d,e] ∨ v = [e,d]) := by
  obtain ⟨i,hi,left,lo⟩ := first
  obtain ⟨l,hl,m⟩ := mid
  obtain ⟨w,hw,right,up⟩ := last
  have budget : h.sum+v.sum ≤ k := by omega
  obtain ⟨vsum,x,y,hxy,lx,ly,_⟩ := first_middle (by omega) cost fit ph hi hl left m
  constructor
  · by_cases lt : a < b
    · obtain ⟨j,hj,q⟩ := second lt
      obtain ⟨_,_,f,_,hf⟩ := first_second ha cost fit ph hi hj left q
      have eq : a+f = h.sum := by rcases hf with rfl | rfl <;> simp [Nat.add_comm]
      rw [show f = b by omega] at hf
      exact hf
    · have le := lo (by omega)
      rw [hxy, List.sum_cons, List.sum_cons, List.sum_nil] at cost
      exact Or.inl (by rw [hxy, show x = a by omega, show y = b by omega])
  · by_cases lt : e < d
    · obtain ⟨u,hu,q⟩ := pen lt
      obtain ⟨_,_,f,_,hf⟩ := penultimate_last budget pv (by omega) hu hw q right
      have eq : f+e = v.sum := by rcases hf with rfl | rfl <;> simp [Nat.add_comm]
      rw [show f = d by omega] at hf
      exact hf
    · have le := up (by omega)
      obtain ⟨p,q,hpq,ap,aq⟩ := (last_iff budget hw pv).mp right
      rw [hpq, List.sum_cons, List.sum_cons, List.sum_nil] at vsum
      exact Or.inl (by rw [hpq, show p = d by omega, show q = e by omega])

/-- It suffices to compare the canonical centres at five explicit
    positions. Some coincide when either pair has equal entries. -/
theorem samples {k r a b d e : Nat} {h v : List Nat}
    (ha : 0 < a) (ab : a ≤ b) (he : 0 < e) (ed : e ≤ d)
    (total : a+b+d+e = r) (cost : h.sum+v.sum = r) (fit : r ≤ k)
    (ph : ∀ x ∈ h, 0 < x) (pv : ∀ x ∈ v, 0 < x)
    (agree : ∀ i ∈ [a-1,a,b,k-d,k-e], centre k h v i = centre k [a,b] [d,e] i) :
    (h = [a,b] ∨ h = [b,a]) ∧ (v = [d,e] ∨ v = [e,d]) := by
  apply identify ha ab he ed total cost fit ph pv
  · refine ⟨a-1, by omega, ?_, by omega⟩
    rw [agree _ (by simp), centres ha ab he ed total fit (by omega),
        ite_eq_left (show a-1 < a by omega)]
  · intro lt
    refine ⟨a, by omega, ?_⟩
    rw [agree _ (by simp), centres ha ab he ed total fit (by omega),
        ite_eq_right (Nat.lt_irrefl a), ite_eq_left lt]
  · refine ⟨b, by omega, ?_⟩
    rw [agree _ (by simp), centres ha ab he ed total fit (by omega),
        ite_eq_right (show ¬ b < a by omega), ite_eq_right (Nat.lt_irrefl b),
        ite_eq_left (show b < k-d by omega)]
  · intro lt
    refine ⟨k-d, by omega, ?_⟩
    rw [agree _ (by simp), centres ha ab he ed total fit (by omega),
        ite_eq_right (show ¬ k-d < a by omega), ite_eq_right (show ¬ k-d < b by omega),
        ite_eq_right (Nat.lt_irrefl (k-d)), ite_eq_left (show k-d < k-e by omega)]
  · refine ⟨k-e, by omega, ?_, by omega⟩
    rw [agree _ (by simp), centres ha ab he ed total fit (by omega),
        ite_eq_right (show ¬ k-e < a by omega), ite_eq_right (show ¬ k-e < b by omega),
        ite_eq_right (show ¬ k-e < k-d by omega), ite_eq_right (Nat.lt_irrefl (k-e))]

end PrimeGeometry.Squares.Paired
