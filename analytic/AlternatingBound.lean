module

public import AlternatingFloor

/-!
# Square-root bound for alternating reciprocal samples

When consecutive quotients agree, the last two samples cancel. Before
the square root there are at most √n steps. Beyond it, the quotient
is at most √n and every change decreases it by at least one.
-/

public section

namespace PrimeGeometry.Layers

open Finset

private def remaining (n i : ℕ) : ℕ :=
  (n.sqrt - i) + min n.sqrt (n / (i+1))

private lemma remaining_step (n i : ℕ) :
    remaining n (i+1) ≤ remaining n i ∧
      (n / (i+1) ≠ n / (i+2) → remaining n (i+1) < remaining n i) := by
  have hdiv : n / (i+2) ≤ n / (i+1) := Nat.div_le_div_left (by omega) (by omega)
  unfold remaining
  rw [show i+1+1 = i+2 by rfl]
  by_cases hs : i < n.sqrt
  · have := min_le_min_left n.sqrt hdiv
    omega
  have hsmall : n / (i+1) < n.sqrt + 1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    exact (Nat.lt_succ_sqrt n).trans_le (Nat.mul_le_mul_left _ (by omega))
  rw [min_eq_right (hdiv.trans (Nat.le_of_lt_succ hsmall)),
    min_eq_right (Nat.le_of_lt_succ hsmall)]
  omega

/-- A uniform bound on each value gives a square-root bound on the
entire alternating sum, with no regularity requirement on f. -/
theorem alternating_quotient_bound {n : ℕ} {f : ℕ → ℝ} {A : ℝ}
    (ha : 0 ≤ A) (hf : ∀ j : ℕ, 1 ≤ j → j ≤ n → |f j| ≤ A) :
    |∑ i ∈ range n, (-1 : ℝ)^i * f (n / (i+1))| ≤ 2 * (n.sqrt : ℝ) * A := by
  let S (m : ℕ) := ∑ i ∈ range m, (-1 : ℝ)^i * f (n / (i+1))
  let B (i : ℕ) := 2 * n.sqrt + 1 - remaining n i
  have hs (i : ℕ) : S (i+1) = S i + (-1 : ℝ)^i * f (n / (i+1)) :=
    sum_range_succ _ _
  have hterm (i : ℕ) (hi : i < n) : |(-1 : ℝ)^i * f (n / (i+1))| ≤ A := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hf _ (Nat.div_pos hi (by omega)) (Nat.div_le_self _ _)
  have hb (i : ℕ) : remaining n i ≤ 2 * n.sqrt := by unfold remaining; omega
  -- Keep two consecutive prefixes so that a repeated quotient is free.
  have hprefix (i : ℕ) (hi : i < n) :
      |S i| ≤ (B i : ℝ)*A ∧ |S (i+1)| ≤ (B i : ℝ)*A := by
    induction i with
    | zero =>
      have h₀ : S 0 = 0 := by simp [S]
      have h₁ : (1 : ℝ) ≤ B 0 := by exact_mod_cast (show 1 ≤ B 0 by unfold B; have := hb 0; omega)
      rw [hs, h₀, zero_add, abs_zero]
      exact ⟨by positivity, (hterm 0 hi).trans (le_mul_of_one_le_left ha h₁)⟩
    | succ i ih =>
      obtain ⟨h₀,h₁⟩ := ih (by omega)
      obtain ⟨hmono,hstrict⟩ := remaining_step n i
      have hinc : (B i : ℝ)*A ≤ (B (i+1) : ℝ)*A := by
        apply mul_le_mul_of_nonneg_right _ ha
        exact_mod_cast (show B i ≤ B (i+1) by unfold B; omega)
      refine ⟨h₁.trans hinc, ?_⟩
      by_cases heq : n / (i+1) = n / (i+2)
      · have hcancel : S (i+2) = S i := by
          rw [hs (i+1), hs i, pow_succ, heq]
          ring
        rw [hcancel]
        exact h₀.trans hinc
      · have hmore : (B i : ℝ) + 1 ≤ B (i+1) := by
          have := hstrict heq
          have := hb i
          exact_mod_cast (show B i + 1 ≤ B (i+1) by unfold B; omega)
        rw [hs (i+1)]
        refine (abs_add_le _ _).trans ((add_le_add h₁ (hterm (i+1) hi)).trans ?_)
        simpa [add_mul] using mul_le_mul_of_nonneg_right hmore ha
  by_cases hn : n = 0
  · simp [hn]
  have hp : 1 ≤ remaining n (n-1) := by
    have hs₁ : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    have hd : 1 ≤ n / (n-1+1) := Nat.div_pos (by omega) (by omega)
    unfold remaining
    omega
  have hlast := (hprefix (n-1) (by omega)).2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hlast
  refine hlast.trans (mul_le_mul_of_nonneg_right ?_ ha)
  exact_mod_cast (show B (n-1) ≤ 2 * n.sqrt by unfold B; omega)

/-- Cancellation along the integer quotients costs at most two square roots. -/
theorem alt_bound_sqrt {n : ℕ} {f : ℕ → ℝ} {A : ℝ}
    (ha : 0 ≤ A) (hf : ∀ j : ℕ, 1 ≤ j → j ≤ n → |f j| ≤ A) :
    |alt n f| ≤ 2 * (n.sqrt : ℝ) * A := by
  rw [alt_eq]
  exact alternating_quotient_bound ha hf

/-- A relaxed form for combining with other square-root errors. -/
theorem alt_bound {n : ℕ} {f : ℕ → ℝ} {A : ℝ}
    (ha : 0 ≤ A) (hf : ∀ j : ℕ, 1 ≤ j → j ≤ n → |f j| ≤ A) :
    |alt n f| ≤ 6 * (↑n.sqrt + 1 : ℝ) * A := by
  refine (alt_bound_sqrt ha hf).trans (mul_le_mul_of_nonneg_right ?_ ha)
  linarith [Nat.cast_nonneg (α := ℝ) n.sqrt]

end PrimeGeometry.Layers
