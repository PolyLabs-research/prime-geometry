module

public import StairDiv

/-!
# Balanced powers in the staircase period

Each prime power in the LCM must occur in one difference of squares.
For exponent `2t+1`, concentrating at least `t+2` copies of the prime
on one side already costs at least as much length as the balanced split.
-/

public section

namespace PrimeGeometry.Layers

private theorem factorization_fold_lcm {p e a : ℕ} {xs : List ℕ}
    (hd : e ≤ (xs.foldl Nat.lcm a).factorization p) :
    e ≤ a.factorization p ∨ ∃ x ∈ xs, e ≤ x.factorization p := by
  induction xs generalizing a with
  | nil => exact Or.inl hd
  | cons x xs ih =>
    rcases ih (a := a.lcm x) hd with h | ⟨y, hy, h⟩
    · by_cases ha : a = 0
      · exact Or.inl (by simpa [ha] using h)
      by_cases hx : x = 0
      · exact Or.inr ⟨x, List.mem_cons_self, by simpa [hx] using h⟩
      rw [Nat.factorization_lcm ha hx, Finsupp.sup_apply] at h
      rcases le_max_iff.mp h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_self, h⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, h⟩

private theorem sides_of_pow_dvd {p e k : ℕ} (hp : p.Prime) (he : 0 < e)
    (hd : p^e ∣ stairPeriod k) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b ≤ 2*k ∧
      e ≤ a.factorization p + b.factorization p := by
  have h := (hp.pow_dvd_iff_le_factorization (stairPeriod_ne_zero k)).mp hd
  rw [stairPeriod] at h
  rcases factorization_fold_lcm h with h | ⟨x, hx, h⟩
  · simp at h
    omega
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, j, hj, rfl⟩ := hx
    rw [Nat.sq_sub_sq, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply] at h
    exact ⟨i+j, i-j, by omega, by omega, by omega, h⟩

private theorem side_lower {p t a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (h : t ≤ a.factorization p) : p^t ≤ a :=
  Nat.le_of_dvd ha ((hp.pow_dvd_iff_le_factorization ha.ne').mpr h)

/-- A single unbalanced side already costs the entire balanced sum. -/
private theorem long_side {p t a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (h : t+2 ≤ a.factorization p) : (p+1)*p^t ≤ a := by
  have hi : p+1 ≤ p^2 := by nlinarith [hp.two_le]
  calc
    _ ≤ p^2*p^t := Nat.mul_le_mul_right _ hi
    _ = p^(t+2) := by rw [mul_comm, pow_add]
    _ ≤ a := side_lower hp ha h

/-- A power of odd exponent requires room for the two balanced sides. -/
theorem balanced_necessary {p t k : ℕ} (hp : p.Prime)
    (hd : p^(t+t+1) ∣ stairPeriod k) : (p+1)*p^t ≤ 2*k := by
  obtain ⟨a,b,ha,hb,hs,he⟩ := sides_of_pow_dvd hp (by omega) hd
  by_cases h₁ : t+2 ≤ a.factorization p
  · have := long_side hp ha h₁
    omega
  by_cases h₂ : t+2 ≤ b.factorization p
  · have := long_side hp hb h₂
    omega
  have hua := side_lower hp ha (show t ≤ a.factorization p by omega)
  have hub := side_lower hp hb (show t ≤ b.factorization p by omega)
  rw [add_mul, one_mul, ← pow_succ']
  rcases (show t+1 ≤ a.factorization p ∨ t+1 ≤ b.factorization p by omega) with h | h
  · have := side_lower hp ha h
    omega
  · have := side_lower hp hb h
    omega

/-- For positive t, the balanced odd split has the correct parity. -/
theorem balanced_odd_iff {p t k : ℕ} (hp : p.Prime) (ht : 1 ≤ t) :
    p^(t+t+1) ∣ stairPeriod k ↔ (p+1)*p^t ≤ 2*k := by
  refine ⟨balanced_necessary hp, fun h => ?_⟩
  have hmin : 2 ≤ p^t := hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos ht)
  rw [add_assoc, pow_add, pow_succ']
  exact pair_dvd_stairPeriod hp hmin (dvd_pow_self p (by omega)) h

/-- For even exponents the minimum is attained by the square of side p^t. -/
theorem balanced_even_iff {p t k : ℕ} (hp : p.Prime) (ht : 1 ≤ t) :
    p^(t+t) ∣ stairPeriod k ↔ p^t ≤ k := by
  constructor
  · intro hd
    obtain ⟨a,b,ha,hb,hs,he⟩ := sides_of_pow_dvd hp (by omega) hd
    have hcost : 2*p^t ≤ p^(t+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hp.two_le
    by_cases h₁ : t+1 ≤ a.factorization p
    · have := hcost.trans (side_lower hp ha h₁)
      omega
    by_cases h₂ : t+1 ≤ b.factorization p
    · have := hcost.trans (side_lower hp hb h₂)
      omega
    have hua := side_lower hp ha (show t ≤ a.factorization p by omega)
    have hub := side_lower hp hb (show t ≤ b.factorization p by omega)
    omega
  · intro h
    have hmin : 2 ≤ p^t := hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos ht)
    rw [pow_add, ← sq]
    exact sq_dvd_stairPeriod hmin h

end PrimeGeometry.Layers
