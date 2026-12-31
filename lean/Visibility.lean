import LeastPeriod

/-!
# When taking a maximum hides a prime factor of the period

Index distinct monic numerators by coefficient preference. Lower divisor
wins, with smaller index breaking ties. Each label records both pieces.
-/

namespace PrimeGeometry.Layers.Visibility

variable {k : Nat}

/-- The smallest divisor wins. The earlier numerator wins at equality. -/
def Wins (d : Fin k → Nat) (i : Fin k) : Prop :=
  ∀ j, d i ≤ d j ∧ (d i = d j → i.val ≤ j.val)

/-- A changed label means that one winner has a strictly lower divisor
    on the side where it wins. The converse holds even at ties. -/
theorem changed_iff {d e : Fin k → Nat} {i j : Fin k}
    (a : Wins d i) (b : Wins e j) :
    (i, d i) ≠ (j, e j) ↔ d i < e i ∨ e j < d j := by
  constructor
  · intro ne
    have hi := a j
    have hj := b i
    apply Classical.byContradiction
    intro no
    have same : i = j := by apply Fin.ext; omega
    exact ne (Prod.ext same (by change d i = e j; omega))
  · intro h eq
    obtain ⟨rfl, same⟩ := Prod.mk.inj eq
    omega

/-- The label at a width, including the divisor. -/
def label (d : Nat → Fin k → Nat) (w : Nat → Fin k) (n : Nat) :=
  (w n, d n (w n))

/-- An entire shift disappears exactly when every winner's divisor is
    at least as high on its winning side as it is on the opposite side. -/
theorem hidden_iff (d : Nat → Fin k → Nat) (w : Nat → Fin k)
    (wins : ∀ n, Wins (d n) (w n)) (t : Nat) :
    (∀ n, label d w (n+t) = label d w n) ↔
    ∀ n, d (n+t) (w n) ≤ d n (w n) ∧ d n (w (n+t)) ≤ d (n+t) (w (n+t)) := by
  apply forall_congr'
  intro n
  rw [← Classical.not_not (a := label d w (n+t) = label d w n)]
  change ¬ ((w (n+t), d (n+t) (w (n+t))) ≠ (w n, d n (w n))) ↔ _
  rw [changed_iff (wins (n+t)) (wins n)]
  omega

/-- One visible change per prime preserves the full joint period. -/
theorem no_loss (d : Nat → Fin k → Nat) (w : Nat → Fin k)
    (wins : ∀ n, Wins (d n) (w n)) (M : Nat) (pos : 0 < M)
    (rep : ∀ n, d (n+M) = d n)
    (visible : ∀ q, PeriodPrime q → q ∣ M → ∃ n,
        d n (w n) < d (n+M/q) (w n) ∨
        d (n+M/q) (w (n+M/q)) < d n (w (n+M/q)))
    (N t : Nat) (eventual : ∀ n, N ≤ n → label d w (n+t) = label d w n) :
    M ∣ t := by
  have periodic : ∀ n, label d w (n+M) = label d w n := by
    apply (hidden_iff d w wins M).mpr
    intro n
    rw [rep n]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  refine least_of_prime_shifts _ M pos periodic ?_ N t eventual
  intro q prime dv
  obtain ⟨n,h⟩ := visible q prime dv
  exact ⟨n, Ne.symm ((changed_iff (wins n) (wins (n+M/q))).mpr h)⟩

/-- With two candidates, a sufficiently large ratio of the remaining
    multipliers forces the cheaper side to win. Ties after the shift
    can be resolved in either direction. -/
theorem ratio_forces_change {a a' b b' x y cap : Nat}
    (lower : a < a') (bound : a ≤ cap) (ratio : cap*x < y)
    (other : 0 < b) (positive : 0 < x)
    (old new : Bool) (h₁ : a*x < b*y → old = true)
    (h₂ : new = true → a'*x ≤ b'*y) :
    (old, min (a*x) (b*y)) ≠ (new, min (a'*x) (b'*y)) := by
  have strict : a*x < b*y := Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right x bound) ratio)
    (Nat.le_mul_of_pos_left y other)
  intro eq
  obtain ⟨same, denom⟩ := Prod.mk.inj eq
  have after := h₂ (same.symm.trans (h₁ strict))
  rw [Nat.min_eq_left (Nat.le_of_lt strict), Nat.min_eq_left after] at denom
  exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right lower positive)) denom

end PrimeGeometry.Layers.Visibility
