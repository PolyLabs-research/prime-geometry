module

public import OverlapWeight
public import OverlapSupport
public import OverlapWindow

/-!
# A shrinking fraction of rows with growing multiplicity

At square height m² keep just the rows j with 15L ≤ ⌊m²/j⌋ < m,
where L = 1 + ⌊log m⌋. Every such row belongs to at least 2L
original comparisons. Their signed bound remains equivalent to RH.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset Real

/-- The signed comparison using only the middle range of quotients. -/
noncomputable def overlapCore (m : ℕ) : ℝ :=
  ∑ j ∈ Ioc m (m^2/(15*overlapLevel m)),
    rowWeight (depthWeight (overlapCut m)) (m^2/j) * (thetaError j - thetaError (j-1))

theorem overlap_core_coverage {m j : ℕ} (hj : j ∈ Ioc m (m^2/(15*overlapLevel m))) :
    15 * overlapLevel m ≤ m^2/j ∧ m^2/j < m ∧
      2 * overlapLevel m ≤ (Ioc (m^2/j/5) (m^2/j/3)).card := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
  have hp : 0 < j := by omega
  have hL : 0 < overlapLevel m := Nat.succ_pos _
  have hm : 0 < m := Nat.pos_of_ne_zero fun he => by simp [he] at hl hu; omega
  have hq : 15 * overlapLevel m ≤ m^2/j := by
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 15 * overlapLevel m)).mp hu
  refine ⟨hq, (Nat.div_lt_iff_lt_mul hp).mpr ?_, ?_⟩
  · rw [sq]
    exact Nat.mul_lt_mul_of_pos_left hl hm
  · rw [Nat.card_Ioc]
    omega

/-- Even allowing for the growing row weights, discarding j ≤ m stays
within the target scale. -/
theorem overlap_core_drop (m : ℕ) (hm : 2 ≤ m) :
    |growingTail m - overlapCore m| ≤ 675 * (log 4 + 1) * (m * log (m:ℝ)^2) := by
  rw [growingTail_rows m hm, overlapCore]
  have hk : 1 ≤ overlapCut m := by unfold overlapCut overlapLevel; omega
  refine (drop_bottom_rows (fun j => rowWeight (depthWeight (overlapCut m)) (m^2/j))
    (B := 3 * (overlapCut m:ℝ)^2) (by positivity)
    (fun j => rowWeight_bound _ _ hk) m _).trans ?_
  have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
  calc
    _ ≤ 3 * (15 * log (m:ℝ))^2 * (log 4 + 1) * m := by
      gcongr
      exact overlapCut_bound m hm
    _ = _ := by ring

/-- Unconditional recovery up to the allowed error from the signed sum
on a shrinking fraction of the rows. -/
theorem overlap_core_error : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, 2 ≤ m →
    |tilted thetaError (m^2) + overlapCore m| ≤ B * (m * log (m:ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := overlap_growing_error
  have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
  refine ⟨C + 675 * (log 4 + 1), by positivity, fun m hm => ?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h m hm), abs_le.mp (overlap_core_drop m hm)]

/-- It remains to control the signed sum on the retained rows. -/
theorem overlap_core_iff_RH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
      |overlapCore m| ≤ C * (m * log (m:ℝ)^2)) ↔ RiemannHypothesis := by
  obtain ⟨B,hB,h⟩ := overlap_core_error
  exact overlap_transfer overlapCore hB h

end PrimeGeometry.Layers
