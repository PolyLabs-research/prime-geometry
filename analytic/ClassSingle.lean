module

public import ClassBound
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The highest power of two occupies a class by itself

For a power of two in the upper half, all other positive multiples lie
outside the width range. If this width also exceeds the endpoint, its
entire contribution to the endpoint cost is a single theta error.
-/

public section

namespace PrimeGeometry.Layers

open Finset

theorem groupCost_single (U u k : ℕ) (g : ℕ → ℝ) (hu : u = 2^k)
    (hle : u ≤ U) (hlt : U < 2*u) :
    |g u| ≤ groupCost U (padicValNat 2) g := by
  have hmem : u ∈ Ioc 0 U := mem_Ioc.mpr ⟨by omega, hle⟩
  have hf : (Ioc 0 U).filter (fun v => padicValNat 2 v = padicValNat 2 u) = {u} := by
    ext v
    rw [mem_filter,mem_Ioc,mem_singleton]
    constructor
    · rintro ⟨⟨hv,hv'⟩,hk⟩
      have hdiv : u ∣ v := by
        rw [hu,padicValNat.prime_pow] at hk
        rw [hu,← hk]
        exact pow_padicValNat_dvd
      obtain ⟨i,rfl⟩ := hdiv
      have hi : i < 2 := by
        apply Nat.lt_of_mul_lt_mul_left (a := u)
        omega
      have hi1 : 1 ≤ i := Nat.pos_of_mul_pos_left hv
      rw [show i = 1 by omega, mul_one]
    · rintro rfl
      exact ⟨⟨by omega,hle⟩,rfl⟩
  unfold groupCost
  have h := single_le_sum (s := (Ioc 0 U).image (padicValNat 2))
    (f := fun j => |∑ v ∈ (Ioc 0 U).filter (fun v => padicValNat 2 v = j), g v|)
    (fun _ _ => abs_nonneg _) (mem_image_of_mem (padicValNat 2) hmem)
  rwa [hf,sum_singleton] at h

theorem class_single (m d e u k : ℕ)
    (hu : u = 2^k) (he : 1 ≤ e) :
    let a := 15 * overlapLevel m
    let r := shiftDepth m a
    a*e ≤ u → u ≤ 2*a*r → 2*a*r < 2*u →
      |mergedWidth m a r d e u * thetaError (m^2/(a*e))| ≤ endpointCost m d e := by
  intro a r hA hle hlt
  have ha : 1 ≤ a := by unfold a overlapLevel; omega
  rw [← classEndpoint_high m (a*e) u (Nat.mul_pos ha he) hA]
  exact groupCost_single _ u k (fun v => mergedWidth m a r d e v * classEndpoint m (a*e) v)
    hu hle hlt

end PrimeGeometry.Layers
