module

public import FirstPair
public import FirstObstruction

/-!
# Separation of the two readings at square heights

The same monotone curve that gives bounded equal-weight contrasts
at all heights violates the weighted bound even just on squares.
-/

public section

namespace PrimeGeometry.Layers

open Filter Asymptotics Real

theorem first_pair_separation :
    ∃ f : ℕ → ℝ, f 0 = 0 ∧ (f =o[atTop] fun n => (n:ℝ)) ∧
      (∀ n : ℕ, |f (n+1) - f n| ≤ 1) ∧ StrictMono (fun n : ℕ => 3*(n:ℝ) + f n) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, |contrast f N 1| ≤ C) ∧ ¬ FirstSquareBound f := by
  obtain ⟨f,h₀,ho,hstep,hmono,hc,hbad⟩ := first_monotone_obstruction
  have hl (n : ℕ) : |f n| ≤ (n:ℝ) := by
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith only [abs_sub_abs_le_abs_sub (f (n+1)) (f n), hstep n, ih]
  refine ⟨f,h₀,ho,hstep,hmono,hc,fun h => hbad ((first_pair_iff f ?_ ?_).mp h)⟩
  · exact ⟨1, zero_le_one, fun n => by simpa using hl n⟩
  · refine ⟨1,zero_le_one,fun n => (hstep n).trans ?_⟩
    rw [one_mul]
    exact le_add_of_nonneg_left (log_nonneg (by simp))

end PrimeGeometry.Layers
