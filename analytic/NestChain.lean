module

public import RepeatWitness

/-!
# Collecting the nested samples from a band endpoint

For each fixed p the only possible interior denominators are p times
powers of two below A. This reindexing separates the coefficient, which
depends only on the valuation of p, from the sample at that denominator.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- Contribution in class k from t doublings of a location in class h. -/
noncomputable def nestFactor (h k t : ℕ) : ℝ :=
  if h ≤ k ∧ k ≤ h+t then
    (if k = h+t then 1 else -1) * (2:ℝ)^(k-h-1)
  else 0

/-- The sum at a fixed band location is a single chain. A uniform
upper bound T for the number of terms can be used at every location. -/
theorem nest_chain (A p k T : ℕ) (x : ℕ → ℝ) (hp : 1 ≤ p) (hA : A ≤ 2^T) :
    (∑ b ∈ Ioc 0 (A-1), repeatDyadic p b k * x b) =
      ∑ t ∈ range T, nestFactor (padicValNat 2 p) k t *
        (if p*2^t < A then x (p*2^t) else 0) := by
  let idx := fun b : ℕ => padicValNat 2 (b/p)
  have hidx (t : ℕ) : idx (p*2^t) = t := by
    simp [idx, Nat.mul_div_cancel_left _ hp]
  have hfilter : (∑ b ∈ Ioc 0 (A-1), repeatDyadic p b k * x b) =
      ∑ b ∈ (Ioc 0 (A-1)).filter (fun b => b = p*2^(idx b)), repeatDyadic p b k * x b := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro b hb h
    have hn : b ≠ p*2^(idx b) := fun he => h (mem_filter.mpr ⟨hb,he⟩)
    unfold idx at hn
    simp [repeatDyadic, hn]
  rw [hfilter]
  simp only [mul_ite, mul_zero, ← sum_filter]
  refine sum_bij' (fun b _ => idx b) (fun t _ => p*2^t) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨h,he⟩ := mem_filter.mp hb
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp h
    have hlt : p*2^(idx b) < A := by omega
    refine mem_filter.mpr ⟨mem_range.mpr ?_,hlt⟩
    by_contra! hn
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    exact (not_lt_of_ge (hA.trans (hpow.trans (Nat.le_mul_of_pos_left _ hp)))) hlt
  · intro t ht
    have hlt := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp (by positivity),by omega⟩, by rw [hidx]⟩
  · exact fun b hb => (mem_filter.mp hb).2.symm
  · exact fun t _ => hidx t
  · intro b hb
    have he := (mem_filter.mp hb).2
    rw [← he]
    unfold idx at he ⊢
    simp only [repeatDyadic, nestFactor, and_iff_right he]

end PrimeGeometry.Layers
