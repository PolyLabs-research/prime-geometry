import Std

/-!
# Certifying the shortest eventual period of a periodic sequence

An eventual shift t on a sequence with known period M gives a period
gcd(M,t) everywhere. To certify minimality it suffices to rule out a
cover of the proper divisors. Testing M/q for each prime divisor q of M
is one such cover. These results apply to the sequence of formula
labels as well as to the sequence of winning partitions.
-/

namespace PrimeGeometry.Layers

private theorem add_multiple {α : Type} {f : Nat → α} {m : Nat}
    (rep : ∀ n, f (n+m) = f n) (n k : Nat) : f (n+m*k) = f n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, rep, ih]

private theorem gcd_period {α : Type} (f : Nat → α) (m t : Nat)
    (a : ∀ n, f (n+m) = f n) (b : ∀ n, f (n+t) = f n) :
    ∀ n, f (n+Nat.gcd m t) = f n := by
  induction m, t using Nat.gcd.induction with
  | H0 t => simpa using b
  | H1 m t _ ih =>
    rw [Nat.gcd_rec]
    refine ih ?_ a
    intro n
    rw [← add_multiple a (n+t%m) (t/m), Nat.add_assoc, Nat.mod_add_div, b]

/-- A sufficiently late repetition propagates back to the start. -/
theorem gcd_eventual_period {α : Type} (f : Nat → α) (M : Nat) (pos : 0 < M)
    (rep : ∀ n, f (n+M) = f n) (N t : Nat) (ht : ∀ n, N ≤ n → f (n+t) = f n) :
    ∀ n, f (n+Nat.gcd M t) = f n := by
  apply gcd_period f M t rep
  intro n
  have big := ht (n+M*N) (Nat.le_trans (Nat.le_mul_of_pos_left N pos) (Nat.le_add_left _ _))
  rw [Nat.add_right_comm n _ t, add_multiple rep, add_multiple rep] at big
  exact big

/-- It suffices to disprove one multiple of each proper divisor. -/
theorem least_of_proper_shifts {α : Type} (f : Nat → α) (M : Nat) (pos : 0 < M)
    (rep : ∀ n, f (n+M) = f n)
    (fail : ∀ d, d ∣ M → d < M → ∃ s, d ∣ s ∧ ∃ n, f (n+s) ≠ f n)
    (N t : Nat) (ht : ∀ n, N ≤ n → f (n+t) = f n) : M ∣ t := by
  have le := Nat.gcd_le_left t pos
  by_cases eq : Nat.gcd M t = M
  · exact Nat.gcd_eq_left_iff_dvd.mp eq
  obtain ⟨s,⟨k,rfl⟩,n,e⟩ := fail _ (Nat.gcd_dvd_left M t) (by omega)
  exact False.elim (e (add_multiple (gcd_eventual_period f M pos rep N t ht) n k))

/-- An explicit list of shifts may be used when every proper divisor
    divides one of the listed shifts. -/
theorem least_of_cover {α : Type} (f : Nat → α) (M : Nat) (tests : List Nat)
    (pos : 0 < M) (rep : ∀ n, f (n+M) = f n)
    (cover : ∀ d, d ∣ M → d < M → ∃ s ∈ tests, d ∣ s)
    (fail : ∀ s ∈ tests, ∃ n, f (n+s) ≠ f n)
    (N t : Nat) (ht : ∀ n, N ≤ n → f (n+t) = f n) : M ∣ t := by
  refine least_of_proper_shifts f M pos rep ?_ N t ht
  intro d dv lt
  obtain ⟨s,mem,h⟩ := cover d dv lt
  exact ⟨s,h,fail s mem⟩

/-- The elementary divisor definition of primality, using only Lean Std. -/
def PeriodPrime (q : Nat) : Prop := 1 < q ∧ ∀ d, d ∣ q → d = 1 ∨ d = q

private theorem has_prime_divisor (m : Nat) (hm : 1 < m) :
    ∃ q, PeriodPrime q ∧ q ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases prime : ∀ d, d ∣ m → d = 1 ∨ d = m
    · exact ⟨m,⟨hm,prime⟩,Nat.dvd_refl _⟩
    simp only [Classical.not_forall, not_or] at prime
    obtain ⟨d,dv,h1,h2⟩ := prime
    have pos := Nat.pos_of_dvd_of_pos dv (by omega)
    have le := Nat.le_of_dvd (by omega) dv
    obtain ⟨q,pq,hq⟩ := ih d (by omega) (by omega)
    exact ⟨q,pq,Nat.dvd_trans hq dv⟩

/-- Testing a single shift for each prime divisor of the known period
    certifies the least period, even when the competitor starts later. -/
theorem least_of_prime_shifts {α : Type} (f : Nat → α) (M : Nat) (pos : 0 < M)
    (rep : ∀ n, f (n+M) = f n)
    (fail : ∀ q, PeriodPrime q → q ∣ M → ∃ n, f (n+M/q) ≠ f n)
    (N t : Nat) (ht : ∀ n, N ≤ n → f (n+t) = f n) : M ∣ t := by
  refine least_of_proper_shifts f M pos rep ?_ N t ht
  intro d dv lt
  obtain ⟨k,eq⟩ := dv
  have large : 1 < k := Nat.lt_of_mul_lt_mul_left (a := d) (by rw [Nat.mul_one,← eq]; exact lt)
  obtain ⟨q,pq,qk⟩ := has_prime_divisor k large
  have qm : q ∣ M := eq ▸ Nat.dvd_mul_left_of_dvd qk d
  refine ⟨M/q,?_,fail q pq qm⟩
  rw [eq,Nat.mul_div_assoc d qk]
  exact Nat.dvd_mul_right _ _

end PrimeGeometry.Layers
