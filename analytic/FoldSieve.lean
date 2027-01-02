module

public import FoldMultiple

/-!
# Removing any finite collection of progressions

Intersecting the multiples of q with the multiples of p gives the
multiples of their least common multiple. Hence each exclusion can at
most double the previous upper bound, even for composite moduli that
share factors. The exceptional column at one always survives.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real
open ArithmeticFunction (abs_moebius_le_one)
open scoped ArithmeticFunction.Moebius

noncomputable def foldSieve (n D : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ k ∈ Ioc D n with (∀ p ∈ s, ¬ p ∣ k), directCoeff D k * directValue n k

/-- Only squarefree divisors avoiding all the moduli can index
nonzero blocks. -/
def foldIndices (D : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (Ioc 0 D).filter (fun d => μ d ≠ 0 ∧ ∀ p ∈ s, ¬ p ∣ d)

private noncomputable def foldMasked (n : ℕ) (s : Finset ℕ) (k : ℕ) : ℝ :=
  if ∀ p ∈ s, ¬ p ∣ k then directValue n k else 0

private noncomputable def foldCell (n d : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 (n/d), foldMasked n s (d*j)

private theorem foldCell_insert (n d p : ℕ) (s : Finset ℕ) (hd : 1 ≤ d) (hp : 1 < p) :
    foldCell n d (insert p s) = foldCell n d s - foldCell n (d.lcm p) s := by
  unfold foldCell
  rw [← fold_progression n d p hd hp.le (foldMasked n s),sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : p ∣ d*j <;> simp [foldMasked, h]

private theorem foldCell_bound (n d : ℕ) (s : Finset ℕ) (hd : 1 ≤ d)
    (hs : ∀ p ∈ s, 1 < p) :
    |foldCell n d s| ≤ (2:ℝ)^s.card * (1 + log (n:ℝ)) := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simpa [foldCell, foldMasked, direct_block_exact] using direct_block_bound n d hd
  | @insert p s hps ih =>
    rw [forall_mem_insert] at hs
    rw [foldCell_insert n d p s hd hs.1, card_insert_of_notMem hps, pow_succ]
    refine (abs_sub _ _).trans ((add_le_add (ih _ hd hs.2)
      (ih _ (Nat.lcm_pos hd hs.1.le) hs.2)).trans ?_)
    exact le_of_eq (by ring)

/-- Count only the nonzero surviving cells in the sieve cost. -/
theorem fold_sieve_sparse (n D : ℕ) (s : Finset ℕ) (hn : 1 ≤ n) (hd : 1 ≤ D)
    (hs : ∀ p ∈ s, 1 < p) :
    |directValue n 1 + foldSieve n D s| ≤
      (2:ℝ)^s.card * (foldIndices D s).card * (1 + log (n:ℝ)) := by
  have h₁ : ∀ p ∈ s, ¬ p ∣ 1 := by
    intro p hp
    have := hs p hp
    simp
    omega
  have he : directValue n 1 + foldSieve n D s =
      ∑ d ∈ Ioc 0 D, (μ d:ℝ) * foldCell n d s := by
    simpa only [foldCell, foldMasked, ite_eq_left h₁,mul_ite,mul_zero,← sum_filter,foldSieve] using
      (direct_invert n D (foldMasked n s) hn hd).symm
  have he' : ∑ d ∈ foldIndices D s, (μ d:ℝ) * foldCell n d s =
      ∑ d ∈ Ioc 0 D, (μ d:ℝ) * foldCell n d s := by
    refine sum_subset (filter_subset _ _) fun d h hd' => ?_
    by_cases hz : μ d = 0
    · simp [hz]
    have hn' : ¬ ∀ p ∈ s, ¬ p ∣ d := fun h' => hd' (mem_filter.mpr ⟨h,hz,h'⟩)
    push Not at hn'
    obtain ⟨p,hp,hv⟩ := hn'
    have hc : foldCell n d s = 0 := by
      refine sum_eq_zero fun j _ => ?_
      exact ite_eq_right (fun h' => h' p hp (hv.trans (dvd_mul_right _ _)))
    simp [hc]
  rw [he,← he']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ foldIndices D s, (2:ℝ)^s.card * (1 + log (n:ℝ)) := by
      refine sum_le_sum fun d h => ?_
      rw [abs_mul]
      have hμ : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans
        (foldCell_bound n d s (mem_Ioc.mp (mem_filter.mp h).1).1 hs)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

/-- The moduli need not be prime or pairwise coprime. -/
theorem fold_sieve_bound (n D : ℕ) (s : Finset ℕ) (hn : 1 ≤ n) (hd : 1 ≤ D)
    (hs : ∀ p ∈ s, 1 < p) :
    |directValue n 1 + foldSieve n D s| ≤ (2:ℝ)^s.card * D * (1 + log (n:ℝ)) := by
  have hl := log_natCast_nonneg n
  have hc : (foldIndices D s).card ≤ D := by
    simpa only [foldIndices,Nat.card_Ioc,Nat.sub_zero] using card_filter_le (Ioc 0 D)
      (fun d => μ d ≠ 0 ∧ ∀ p ∈ s, ¬ p ∣ d)
  refine (fold_sieve_sparse n D s hn hd hs).trans ?_
  gcongr

/-- Reducing D pays for the entire sieve if the new product fits the old cutoff. -/
theorem fold_sieve_budget (n D E : ℕ) (s : Finset ℕ) (hn : 1 ≤ n) (hd : 1 ≤ D)
    (hs : ∀ p ∈ s, 1 < p) (he : 2^s.card * D ≤ E) :
    |directValue n 1 + foldSieve n D s| ≤ E * (1 + log (n:ℝ)) := by
  have hl := log_natCast_nonneg n
  exact (fold_sieve_bound n D s hn hd hs).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by positivity))

/-- At cutoff one all remaining coefficients equal one. This gives
a bound solely in terms of the number of exclusions. -/
theorem fold_sieve_unit (n : ℕ) (s : Finset ℕ) (hn : 1 ≤ n)
    (hs : ∀ p ∈ s, 1 < p) :
    |directValue n 1 + ∑ k ∈ Ioc 1 n with (∀ p ∈ s, ¬ p ∣ k), directValue n k| ≤
      (2:ℝ)^s.card * (1 + log (n:ℝ)) := by
  have he : foldSieve n 1 s = ∑ k ∈ Ioc 1 n with (∀ p ∈ s, ¬ p ∣ k), directValue n k := by
    refine sum_congr rfl fun k h => ?_
    have hk := (mem_Ioc.mp (mem_filter.mp h).1).1
    have hd : k.divisors.filter (fun d => d ≤ 1) = {1} := by
      ext d
      rw [mem_filter, mem_singleton]
      constructor
      · intro h
        have := Nat.pos_of_mem_divisors h.1
        omega
      · rintro rfl
        exact ⟨Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,le_rfl⟩
    simp [directCoeff,hd]
  rw [← he]
  simpa only [Nat.cast_one,mul_one] using fold_sieve_bound n 1 s hn le_rfl hs

end PrimeGeometry.Layers
