module

public import ReversalPack
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A uniform count for any translated residue of a square quotient

Sort the hits by the distance to the next hit. Short returns cost a
harmonic sum. Long returns are sparse by definition. The bound is
independent of the translate and of the prime table.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real

def quotientHits (m u x : ℕ) : Finset ℕ :=
  (Ioc 0 m).filter fun j => u ∣ m^2/j+x

theorem quotientHits_bound (m u x : ℕ) (hu : 1 ≤ u) (hm : u^5 ≤ m) :
    (u:ℝ) * (quotientHits m u x).card ≤ 21 * m * (1 + log (u:ℝ)) := by
  classical
  let S := quotientHits m u x
  have hs (j : ℕ) (hj : j ∈ S) : (0 < j ∧ j ≤ m) ∧ u ∣ m^2/j+x := by
    simpa only [S, quotientHits, mem_filter, mem_Ioc] using hj
  have hl := log_natCast_nonneg u
  by_cases hu' : 4 ≤ u
  case neg =>
    have hcard : (S.card:ℝ) ≤ m := by
      have := card_le_card (show S ⊆ Ioc 0 m from filter_subset _ _)
      exact_mod_cast this.trans (by simp : (Ioc 0 m).card ≤ m)
    have h₁ : (u:ℝ) ≤ 21 := by exact_mod_cast (by omega : u ≤ 21)
    change (u:ℝ) * S.card ≤ _
    exact (mul_le_mul h₁ hcard (by positivity) (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  let far := S.filter fun j => ∀ k ∈ S, j < k → j+u ≤ k
  let near := fun h => S.filter fun j =>
    m ≤ j*u ∧ j+h ∈ S ∧ ∀ k ∈ S, j < k → j+h ≤ k
  have hcover : S ⊆ Ioc 0 (m/u) ∪ far ∪ (Ioc 0 u).biUnion near := by
    intro j hj
    by_cases h : j ≤ m/u
    · exact mem_union_left _ (mem_union_left _ (mem_Ioc.mpr ⟨(hs j hj).1.1,h⟩))
    by_cases hh : ∀ k ∈ S, j < k → j+u ≤ k
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,hh⟩))
    push Not at hh
    obtain ⟨k,hk,hjk,hku⟩ := hh
    let T := S.filter (j < ·)
    have hn : T.Nonempty := ⟨k,mem_filter.mpr ⟨hk,hjk⟩⟩
    let p := T.min' hn
    obtain ⟨hp,hjp⟩ := mem_filter.mp (show p ∈ T from min'_mem T hn)
    have hpk : p ≤ k := min'_le T k (mem_filter.mpr ⟨hk,hjk⟩)
    have hmu : m < j*u := (Nat.div_lt_iff_lt_mul hu).mp (lt_of_not_ge h)
    refine mem_union_right _ (mem_biUnion.mpr ⟨p-j, mem_Ioc.mpr ⟨by omega,by omega⟩,
      mem_filter.mpr ⟨hj,hmu.le,?_,?_⟩⟩)
    · rwa [Nat.add_sub_of_le hjp.le]
    · intro l hls hjl
      rw [Nat.add_sub_of_le hjp.le]
      exact min'_le T l (mem_filter.mpr ⟨hls,hjl⟩)
  have hfar : u*far.card ≤ 2*m := by
    have hle := separated_card far u 0 m
      (fun j hj => ⟨Nat.zero_le _,(hs j (mem_filter.mp hj).1).1.2⟩)
      (fun _ hj _ hk => (mem_filter.mp hj).2 _ (mem_filter.mp hk).1)
    have := (Nat.le_self_pow (by decide : 5 ≠ 0) u).trans hm
    omega
  have hnear (h : ℕ) (hh : h ∈ Ioc 0 u) :
      (u:ℝ) * (near h).card ≤ 18 * m * (h:ℝ)⁻¹ := by
    obtain ⟨hh₀,hh₁⟩ := mem_Ioc.mp hh
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_right_comm, mul_assoc]
    have hc : u*(h*(near h).card) ≤ 18*m := by
      refine quotientDrop_pack m u h hu' hh₀ hh₁ hm _ ?_
        (fun _ hj _ hk => (mem_filter.mp hj).2.2.2 _ (mem_filter.mp hk).1)
      intro j hj
      obtain ⟨hj',hl,hk,_⟩ := mem_filter.mp hj
      refine ⟨(hs j hj').1.1,hl,(hs _ hk).1.2,?_⟩
      have hd := Nat.dvd_sub (hs _ hj').2 (hs _ hk).2
      rwa [Nat.add_sub_add_right] at hd
    exact_mod_cast hc
  have hsum : S.card ≤ m/u + far.card + ∑ h ∈ Ioc 0 u, (near h).card := by
    have hi := (card_le_card hcover).trans (card_union_le _ _)
    simpa using hi.trans (Nat.add_le_add (card_union_le _ _) card_biUnion_le)
  have hc : (S.card:ℝ) ≤ ↑(m/u) + (far.card:ℝ) + ∑ h ∈ Ioc 0 u, ((near h).card:ℝ) := by
    exact_mod_cast hsum
  apply (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ u)).trans
  have h₁ : (u:ℝ)*↑(m/u) ≤ m := by exact_mod_cast Nat.mul_div_le m u
  have h₂ : (u:ℝ)*far.card ≤ 2*m := by exact_mod_cast hfar
  rw [mul_add, mul_add, mul_sum]
  refine (add_le_add (add_le_add h₁ h₂) (sum_le_sum hnear)).trans ?_
  rw [← mul_sum]
  have hh : ∑ h ∈ Ioc 0 u, (h:ℝ)⁻¹ ≤ 1 + log (u:ℝ) := by
    have H := harmonic_le_one_add_log u
    rw [harmonic_eq_sum_Icc, show Icc 1 u = Ioc 0 u by ext; simp; omega] at H
    push_cast at H
    exact H
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m)]

end PrimeGeometry.Layers
