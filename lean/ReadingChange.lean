import ReadingMinimum

/-!
# Fixed-total tests for varying heights
-/

namespace PrimeGeometry.Squares.ReadingChange

def Pos (xs : List Nat) : Prop := ∀ x ∈ xs, 0 < x

def Early (H P : List Nat) : Prop :=
  (∀ i ∈ P, i < H.sum) ∧
  ∀ h : List Nat, h.sum = H.sum → Pos h →
    (∀ i ∈ P, upper i h = upper i H) → h.Perm H

def Late (V Q : List Nat) : Prop :=
  ∀ w, ReadingWindows.Window V w → ∃ c ∈ Q, ReadingWindows.Contains w c

def tests (k : Nat) (P Q : List Nat) := P ++ Q.map (fun c => k-c)

def Top (d : Nat) (V : List Nat) : Prop := d ∈ V ∧ ∀ x ∈ V, x ≤ d

def Lossless (H P h : List Nat) : Prop :=
  ∀ i ∈ P, 2*H.sum + upper i h = upper i H + 2*h.sum

def Strip : Prop :=
  ∀ H P h : List Nat, ∀ f : Nat → Nat,
    Pos H → Pos h → (∀ i ∈ P, ∃ a ∈ H, i < a) → h.sum < H.sum →
    f 0 = 0 →
    (∀ i ∈ P, ∀ j ∈ P, i ≤ j → f i ≤ f j) →
    (∀ i ∈ P, 0 < f i → upper i h = 0) →
    (∀ i ∈ P, 2*H.sum + upper i h = upper i H + 2*h.sum + 2*f i) →
    ∃ t : List Nat, Pos t ∧ h.sum ≤ t.sum ∧ t.sum < H.sum ∧ Lossless H P t

end PrimeGeometry.Squares.ReadingChange
