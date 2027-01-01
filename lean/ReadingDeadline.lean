import ReadingMotion
import ReadingEven

/-!
# Latest possible change at each surplus

The first height beyond which every minimum is constant has different
formulas for odd and even surpluses. Each is attained. In the short
initial range a single unit raise and a single repeat witness the drop.
-/

namespace PrimeGeometry.Squares.ReadingDeadline

open ReadingChange Readings ReadingMotion

variable {r k l m n : Nat} {H V : List Nat}

/-- Minimum extra height that suffices for every target of total r. -/
def spare (r : Nat) : Nat :=
  if r ≤ 1 then 0
  else max 1 (if r%2 = 0 then r/2-8 else r/2-6)

def deadline (r : Nat) := r + spare r

theorem room (r : Nat) : r ≤ deadline r := by unfold deadline; omega

theorem reverse (fit : H.sum+V.sum ≤ k) (high : deadline (H.sum+V.sum) ≤ l)
    (ph : Pos H) (pv : Pos V) : Transfer k l H V := by
  have fitL := Nat.le_trans (room _) high
  have ok : 3*(H.sum+V.sum) ≤ 2*l+14 ∨
      (H.sum+V.sum)%2 = 0 ∧ 3*(H.sum+V.sum) ≤ 2*l+16 := by
    unfold deadline spare at high
    split at high
    · omega
    · split at high <;> omega
  intro P Q d _ active cap dT shape incl lim id h v
  apply ReadingReverse.bound ReadingTransport.strip fit fitL ok ph pv active cap dT _ incl lim id
  rcases shape with zero | ⟨m, many | ⟨three,wide,_⟩⟩
  · exact .inl zero
  · exact .inr ⟨m,.inl many⟩
  · exact .inr ⟨m,.inr ⟨three,wide⟩⟩

/-- Every two heights from the deadline onwards give the same minimum. -/
theorem stable (hk : deadline (H.sum+V.sum) ≤ k) (hl : deadline (H.sum+V.sum) ≤ l)
    (ph : Pos H) (pv : Pos V) (a : Minimum k H V m) (b : Minimum l H V n) : m = n := by
  have fit := Nat.le_trans (room _) hk
  have fitL := Nat.le_trans (room _) hl
  by_cases special : H = [1] ∧ V.length = 1
  · obtain ⟨rfl,len⟩ := special
    obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp len
    have hd := pv d (by simp)
    have pos : 2 ≤ [1].sum+[d].sum := by simp; omega
    have free : 0 < spare ([1].sum+[d].sum) := by unfold spare; split <;> omega
    unfold deadline at hk hl
    simp only [List.sum_cons, List.sum_nil] at hk hl free
    have := ReadingMotion.unique a (exceptional hd (by omega))
    have := ReadingMotion.unique b (exceptional hd (by omega))
    repeat' first | omega | split at *
  · exact Nat.le_antisymm
      (ReadingMotion.compare fit fitL ph pv special (reverse fit hl ph pv) a b)
      (ReadingMotion.compare fitL fit ph pv special (reverse fitL hk ph pv) b a)

def Changes (r k : Nat) : Prop :=
  ∃ H V : List Nat, Pos H ∧ Pos V ∧ H.sum+V.sum = r ∧
    ∃ m n, Minimum k H V m ∧ Minimum (k+1) H V n ∧ m ≠ n


/-- For every r ≥ 2 there is a target changing on the last possible step. -/
theorem sharp (big : 2 ≤ r) : Changes r (deadline r - 1) := by
  by_cases short : spare r = 1
  · rw [deadline, short, Nat.add_sub_cancel]
    have hd : 0 < r-1 := by omega
    refine ⟨[1],[r-1],by simp [Pos],by simp [Pos]; omega,by simp; omega,
      _,_,exceptional hd (by omega),exceptional hd (by omega),?_⟩
    rw [ite_eq_left (by omega : r = r-1+1),ite_eq_right (by omega : r+1 ≠ r-1+1)]
    omega
  unfold spare at short
  rw [ite_eq_right (by omega : ¬ r ≤ 1)] at short
  by_cases even : r%2 = 0
  · rw [ite_eq_left even] at short
    let a := r/2 - 3
    have ha : 6 ≤ a := by unfold a; omega
    have total : r = 2*a+6 := by unfold a; omega
    have eq : deadline r = r+(a-5) := by
      unfold deadline spare
      rw [ite_eq_right (by omega : ¬ r ≤ 1),ite_eq_left even]
      omega
    refine ⟨[1,a,a],[2,3],by simp [Pos]; omega,by simp [Pos],by simp; omega,_,_,
      ReadingEven.threshold (g := a-6) ha (by omega),
      ReadingEven.threshold (g := a-5) ha (by omega),?_⟩
    split <;> split <;> omega
  · rw [ite_eq_right even] at short
    let a := r/2 - 2
    have ha : 5 ≤ a := by unfold a; omega
    have total : r = 2*a+5 := by unfold a; omega
    have eq : deadline r = r+(a-4) := by
      unfold deadline spare
      rw [ite_eq_right (by omega : ¬ r ≤ 1),ite_eq_right even]
      omega
    refine ⟨[a,a],[2,3],by simp [Pos]; omega,by simp [Pos],by simp; omega,_,_,
      ReadingMinimum.threshold (g := a-5) (by omega) (by decide) (by omega),
      ReadingMinimum.threshold (g := a-4) (by omega) (by decide) (by omega),?_⟩
    split <;> split <;> omega

def Settled (r k : Nat) : Prop :=
  r ≤ k ∧ ∀ H V : List Nat, Pos H → Pos V → H.sum+V.sum = r →
    ∀ i j m n, k ≤ i → k ≤ j → Minimum i H V m → Minimum j H V n → m = n

/-- Exact threshold, including surplus zero and one. -/
theorem settled_iff : Settled r k ↔ deadline r ≤ k := by
  constructor
  · rintro ⟨fit,all⟩
    by_cases big : 2 ≤ r
    · apply Nat.le_of_not_gt
      intro lt
      obtain ⟨H,V,ph,pv,total,_,_,a,b,ne⟩ := sharp big
      exact ne (all H V ph pv total _ _ _ _ (by omega) (by omega) a b)
    · unfold deadline spare
      rw [ite_eq_left (by omega : r ≤ 1)]
      omega
  · intro hi
    refine ⟨Nat.le_trans (room _) hi, ?_⟩
    intro H V ph pv total i j m n a b u v
    exact stable (by rw [total]; omega) (by rw [total]; omega) ph pv u v

end PrimeGeometry.Squares.ReadingDeadline
