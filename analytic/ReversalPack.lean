module

public import ReversalSlope

/-!
# Packing repeated hits with a fixed return distance

Rows j with the next hit at j+h are h apart. Group consecutive starts
by their common quotient drop. Convexity pays for each group's span
using the space before the next group.
-/

public section

namespace PrimeGeometry.Layers

open Finset

theorem separated_card (S : Finset ℕ) (h a b : ℕ)
    (hs : ∀ j ∈ S, a ≤ j ∧ j ≤ b)
    (hp : ∀ j ∈ S, ∀ k ∈ S, j < k → j+h ≤ k) :
    h*S.card ≤ b-a+h := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · let j := S.min' hn
      have hj : j ∈ S := min'_mem S hn
      have hj' := hs j hj
      have ha : ∀ k ∈ S.erase j, j+h ≤ k ∧ k ≤ b := by
        intro k hk
        obtain ⟨hne,hk'⟩ := mem_erase.mp hk
        exact ⟨hp j hj k hk' (lt_of_le_of_ne (min'_le S k hk') (Ne.symm hne)), (hs k hk').2⟩
      have hb := ih (S.erase j) (erase_ssubset hj) (j+h) ha
        (fun i hi k hk => hp i (mem_of_mem_erase hi) k (mem_of_mem_erase hk))
      rw [← card_erase_add_one hj, Nat.mul_add, Nat.mul_one]
      by_cases hle : j+h ≤ b
      · omega
      · have he : S.erase j = ∅ := eq_empty_of_forall_notMem fun k hk =>
          hle ((ha k hk).1.trans (ha k hk).2)
        simp [he]
    · simp [not_nonempty_iff_eq_empty.mp hn]

private theorem pack_aux (m u h : ℕ) (hu : 4 ≤ u) (S : Finset ℕ) (l D : ℕ)
    (hs : ∀ j ∈ S, 1 ≤ j ∧ l ≤ j ∧ j ≤ m ∧
      u ∣ quotientDrop m h j ∧ 1 ≤ quotientDrop m h j ∧ quotientDrop m h j ≤ D)
    (hp : ∀ j ∈ S, ∀ k ∈ S, j < k → j+h ≤ k) :
    u*(h*S.card) ≤ 8*(2*m-l) + u*h*D := by
  induction S using Finset.strongInductionOn generalizing l D with
  | _ S ih =>
    by_cases hn : S.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp hn]
    let a := S.min' hn
    let f := quotientDrop m h
    let A := S.filter (fun j => f j = f a)
    let B := S.filter (fun j => ¬f j = f a)
    have ha : a ∈ S := min'_mem S hn
    have hA : A.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
    let b := A.max' hA
    obtain ⟨hb,hba⟩ := mem_filter.mp (show b ∈ A from max'_mem A hA)
    have hab : a ≤ b := min'_le S b hb
    obtain ⟨ha₁,ha₂,_,_,_,_⟩ := hs a ha
    obtain ⟨hb₁,_,hbm,hbd,hbp,hbD⟩ := hs b hb
    have hm := separated_card A h a b (fun j hj =>
      ⟨min'_le S j (mem_filter.mp hj).1, le_max' A j hj⟩)
      (fun j hj k hk => hp j (mem_filter.mp hj).1 k (mem_filter.mp hk).1)
    have hc := Nat.mul_le_mul_left u hm
    rw [Nat.mul_add] at hc
    have hcard : A.card+B.card = S.card := card_filter_add_card_filter_not _
    rw [← hcard, Nat.mul_add, Nat.mul_add u]
    by_cases hn' : B.Nonempty
    case neg =>
      have hx := quotientDrop_last m h u a b hu ha₁ hab hba.symm (Nat.le_of_dvd hbp hbd)
      have hy := Nat.le_mul_of_pos_right (u*h) hbp
      have hz := Nat.mul_le_mul_left (u*h) hbD
      rw [not_nonempty_iff_eq_empty.mp hn', card_empty, Nat.mul_zero, Nat.mul_zero]
      omega
    let z := B.min' hn'
    have hsmall (k : ℕ) (hk : k ∈ B) : f k + u ≤ f b := by
      obtain ⟨hk',hne⟩ := mem_filter.mp hk
      have hkd := (hs k hk').2.2.2.1
      have hle : f k ≤ f a := quotientDrop_mono m h u a k hu ha₁ (min'_le S k hk')
        (hs a ha).2.2.2.1 hkd
      have hd : u ∣ f a - f k := Nat.dvd_sub (hs a ha).2.2.2.1 hkd
      have := Nat.le_of_dvd (by omega : 0 < f a - f k) hd
      omega
    have hz : z ∈ B := min'_mem B hn'
    obtain ⟨hz',_⟩ := mem_filter.mp hz
    have hzb : b ≤ z := by
      by_contra! he
      have hle : f b ≤ f z := quotientDrop_mono m h u z b hu
        (hs z hz').1 he.le (hs z hz').2.2.2.1 hbd
      have := hsmall z hz
      omega
    have hx := quotientDrop_spacing m h u a b z hu ha₁ hab hzb hba.symm (hsmall z hz)
    have hB : B ⊂ S := ⟨filter_subset _ _, fun hh =>
      (mem_filter.mp (hh ha)).2 rfl⟩
    have hind := ih B hB z (D-1) (by
      intro k hk
      obtain ⟨h₁,_,h₂,h₃,h₄,_⟩ := hs k (mem_filter.mp hk).1
      have hle : quotientDrop m h k + u ≤ quotientDrop m h b := hsmall k hk
      exact ⟨h₁, min'_le B k hk, h₂,h₃,h₄,by omega⟩)
      (fun j hj k hk => hp j (mem_filter.mp hj).1 k (mem_filter.mp hk).1)
    have hDD : u*h*D = u*h*(D-1) + u*h := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (hbp.trans hbD)]
    have hzm := (hs z hz').2.2.1
    omega

/-- A fixed positive return distance h costs at most 18m/(uh) hits. -/
theorem quotientDrop_pack (m u h : ℕ) (hu : 4 ≤ u) (hh : 1 ≤ h) (hh' : h ≤ u)
    (hm : u^5 ≤ m) (S : Finset ℕ)
    (hs : ∀ j ∈ S, 1 ≤ j ∧ m ≤ j*u ∧ j+h ≤ m ∧ u ∣ quotientDrop m h j)
    (hp : ∀ j ∈ S, ∀ k ∈ S, j < k → j+h ≤ k) :
    u*(h*S.card) ≤ 18*m := by
  have hc := pack_aux m u h hu S 0 (h*u^2+1) (by
    intro j hj
    obtain ⟨ha,hl,hb,hd⟩ := hs j hj
    exact ⟨ha,Nat.zero_le _,by omega,hd,quotientDrop_pos m h j ha hh hb,
      quotientDrop_range m h u j ha hl⟩) hp
  have he : u*h*(h*u^2+1) ≤ 2*m := by
    calc
      _ ≤ u*u*(u*u^2+1) := by gcongr
      _ = u^5+u^2 := by ring
      _ ≤ _ := by have := Nat.pow_le_pow_right (by omega : 0 < u) (by decide : 2 ≤ 5); omega
  omega

end PrimeGeometry.Layers
