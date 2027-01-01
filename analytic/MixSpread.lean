module

public import MixMean

/-!
# Sign changes forced by a zero pair mean

The unshifted value has positive weight in every iterated average.
If it is nonzero and the average vanishes, a shifted value of the
opposite sign must occur within the sum of the shifts.
-/

public section

namespace PrimeGeometry.Layers

private theorem pairMean_sign (s : List ℕ) (f : ℕ → ℝ) (c : ℝ) (t : ℕ)
    (h : ∀ x, t ≤ x → x ≤ t + s.sum → 0 ≤ c * f x) :
    0 ≤ c * pairMean s f t ∧ (0 < c * f t → 0 < c * pairMean s f t) := by
  induction s generalizing t with
  | nil =>
    rw [pairMean]
    exact ⟨h t le_rfl (Nat.le_add_right _ _), id⟩
  | cons u us ih =>
    rw [List.sum_cons] at h
    obtain ⟨hl,hp⟩ := ih t (fun x hx hu => h x hx (by omega))
    have hr := (ih (t+u) (fun x hx hu => h x (by omega) (by omega))).1
    rw [pairMean, ← mul_div_assoc, mul_add]
    exact ⟨div_nonneg (add_nonneg hl hr) (by norm_num),
      fun ht => div_pos (add_pos_of_pos_of_nonneg (hp ht) hr) (by norm_num)⟩

/-- A nonzero value at zero forces a strictly opposite sign at a positive shift. -/
theorem pairMean_opposite (s : List ℕ) (f : ℕ → ℝ) (hf : pairMean s f 0 = 0)
    (hn : f 0 ≠ 0) :
    ∃ x : ℕ, 0 < x ∧ x ≤ s.sum ∧ f 0 * f x < 0 := by
  by_contra! h
  have hs : ∀ x, 0 ≤ x → x ≤ 0 + s.sum → 0 ≤ f 0 * f x := by
    intro x _ hx
    rcases Nat.eq_zero_or_pos x with rfl | hx'
    · exact mul_self_nonneg _
    · exact h x hx' (by omega)
  have hp := (pairMean_sign s f (f 0) 0 hs).2 (mul_self_pos.mpr hn)
  rw [hf, mul_zero] at hp
  exact lt_irrefl _ hp

/-- A bound on local oscillation then bounds the value at zero itself. -/
theorem pairMean_oscillation (s : List ℕ) (f : ℕ → ℝ) (hf : pairMean s f 0 = 0)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ x : ℕ, 0 < x → x ≤ s.sum → |f x - f 0| ≤ C) :
    |f 0| ≤ C := by
  by_cases hn : f 0 = 0
  · simpa [hn] using hc
  obtain ⟨x, hx, hu, hs⟩ := pairMean_opposite s f hf hn
  obtain ⟨hl, hr⟩ := abs_le.mp (h x hx hu)
  rcases mul_neg_iff.mp hs with ⟨hp,hm⟩ | ⟨hm,hp⟩
  · rw [abs_of_pos hp]
    linarith
  · rw [abs_of_neg hm]
    linarith

end PrimeGeometry.Layers
