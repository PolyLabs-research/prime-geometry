import LeastPeriod

/-!
If every prime shift admits one candidate which wins on both
sides and changes divisor, even the minimum divisor retains the
full period. Candidate numerators need not be distinct.
See BAND.md for the separate asymptotic argument.
-/

namespace PrimeGeometry.Layers

variable {ι : Type}

/-- The chosen divisor is attained and no greater than any competing divisor. -/
def IsMinimum (d : ι → Nat) (m : Nat) :=
  (∃ i, d i = m) ∧ ∀ i, m ≤ d i

theorem IsMinimum.at_winner {d : ι → Nat} {m : Nat} (minimum : IsMinimum d m)
    {i : ι} (winner : ∀ j, d i ≤ d j) : m = d i := by
  obtain ⟨j, hj⟩ := minimum.1
  exact Nat.le_antisymm (minimum.2 i) (hj ▸ winner j)

/-- A witnessed change under each prime shift rules out every smaller
    eventual period of the minimum itself. -/
theorem minimum_full_period (d : Nat → ι → Nat) (m : Nat → Nat)
    (minimum : ∀ n, IsMinimum (d n) (m n)) (U : Nat) (pos : 0 < U)
    (rep : ∀ n, d (n+U) = d n)
    (witness : ∀ p, PeriodPrime p → p ∣ U → ∃ n i,
      (∀ j, d n i ≤ d n j) ∧
      (∀ j, d (n+U/p) i ≤ d (n+U/p) j) ∧ d (n+U/p) i ≠ d n i) :
    (∀ n, m (n+U) = m n) ∧
    ∀ N t, (∀ n, N ≤ n → m (n+t) = m n) → U ∣ t := by
  have repeatMin : ∀ n, m (n+U) = m n := by
    intro n
    have h := minimum (n+U)
    rw [rep n] at h
    obtain ⟨i, hi⟩ := (minimum n).1
    obtain ⟨j, hj⟩ := h.1
    exact Nat.le_antisymm (hi ▸ h.2 i) (hj ▸ (minimum n).2 j)
  refine ⟨repeatMin, least_of_prime_shifts m U pos repeatMin ?_⟩
  intro p hp dv
  obtain ⟨n,i,left,right,ne⟩ := witness p hp dv
  refine ⟨n, ?_⟩
  rw [(minimum n).at_winner left, (minimum (n+U/p)).at_winner right]
  exact ne

end PrimeGeometry.Layers
