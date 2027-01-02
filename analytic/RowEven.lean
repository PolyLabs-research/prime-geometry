module

public import RowBlocks

/-!
# How much can adjacent prime-power rows cancel?

Every pair of neighbours contains one even index. Among even indices
only powers of two contribute to the von Mangoldt sum. This bounds
the total saving for any family of disjoint pairs.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real ArithmeticFunction

/-- The even prime powers all divide the largest power of two through J. -/
theorem row_even (J : ℕ) (hj : 1 ≤ J) :
    (∑ j ∈ (Ioc 0 J).filter (fun j => 2 ∣ j), vonMangoldt j) ≤ log (J:ℝ) := by
  let m := 2 ^ Nat.log 2 J
  have hm : 0 < m := by unfold m; positivity
  have hle : m ≤ J := Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp hj)
  let s := (Ioc 0 J).filter (fun j => 2 ∣ j)
  calc
    _ = ∑ j ∈ s with j ∣ m, vonMangoldt j := by
      symm
      refine sum_subset (filter_subset _ _) fun j hj' hne => ?_
      by_contra h
      obtain ⟨p,k,hp,_,he⟩ := (isPrimePow_nat_iff j).mp (vonMangoldt_ne_zero_iff.mp h)
      obtain ⟨h1,h2⟩ := mem_filter.mp hj'
      have hdiv : 2 ∣ p ^ k := by rwa [he]
      have htwo := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.prime_two.dvd_of_dvd_pow hdiv)
      rw [← htwo] at he
      have hk : k ≤ Nat.log 2 J :=
        Nat.le_log_of_pow_le (by decide) (he.le.trans (mem_Ioc.mp h1).2)
      exact hne (mem_filter.mpr ⟨hj',he ▸ pow_dvd_pow 2 hk⟩)
    _ ≤ ∑ j ∈ m.divisors, vonMangoldt j := by
      exact sum_le_sum_of_subset_of_nonneg
        (fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, hm.ne'⟩)
        (fun _ _ _ => vonMangoldt_nonneg)
    _ = log (m:ℝ) := vonMangoldt_sum
    _ ≤ _ := log_le_log (by positivity) (Nat.cast_le.mpr hle)

/-- Only the values of the weights at even indices need a bound. -/
theorem row_even_weighted (J : ℕ) (hj : 1 ≤ J) (f : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hf : ∀ j ∈ Ioc 0 J, 2 ∣ j → |f j| ≤ B) :
    (∑ j ∈ (Ioc 0 J).filter (fun j => 2 ∣ j), |vonMangoldt j * f j|) ≤ B * log (J:ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (row_even J hj) hb)
  rw [mul_sum]
  refine sum_le_sum fun j h => ?_
  obtain ⟨hj',he⟩ := mem_filter.mp h
  rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hf j hj' he) vonMangoldt_nonneg

/-- A pair can save at most twice the magnitude at its even index. -/
theorem row_pair_deficit (j : ℕ) (g : ℕ → ℝ) :
    |g j| + |g (j+1)| - |g j + g (j+1)| ≤ 2 * |g (if 2 ∣ j then j else j+1)| := by
  split
  · have h := abs_sub (g j + g (j+1)) (g j)
    rw [add_sub_cancel_left] at h
    linarith
  · have h := abs_sub (g j + g (j+1)) (g (j+1))
    rw [add_sub_cancel_right] at h
    linarith

/-- Total saving in the absolute sum for any disjoint adjacent pairs.
The set s records the first index of each pair. -/
theorem row_pairs_bound (J : ℕ) (hj : 1 ≤ J) (f : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hf : ∀ j ∈ Ioc 0 J, 2 ∣ j → |f j| ≤ B)
    (s : Finset ℕ) (hs : ∀ j ∈ s, 1 ≤ j ∧ j+1 ≤ J) (hdis : ∀ j ∈ s, j+1 ∉ s) :
    (∑ j ∈ s, (|vonMangoldt j * f j| + |vonMangoldt (j+1) * f (j+1)| -
      |vonMangoldt j * f j + vonMangoldt (j+1) * f (j+1)|)) ≤ 2 * (B * log (J:ℝ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (row_even_weighted J hj f B hb hf)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum_of_injOn (fun j => if 2 ∣ j then j else j+1)
  · intro i hi j hj' he
    have h₁ : i+1 ≠ j := fun h => hdis i hi (h.symm ▸ hj')
    have h₂ : j+1 ≠ i := fun h => hdis j hj' (h.symm ▸ hi)
    dsimp only at he
    split_ifs at he <;> omega
  · intro k hk
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hk
    obtain ⟨h₁,h₂⟩ := hs j hj'
    simp only [mem_filter, mem_Ioc]
    split_ifs <;> omega
  · exact fun j _ => row_pair_deficit j (fun i => vonMangoldt i * f i)
  · exact fun _ _ _ => by positivity

end PrimeGeometry.Layers
