import Patterns
import OrbitCount

/-!
# Rotation classes of indexed patterns

Changing the origin preserves the least period. Every rotation class
therefore contains d distinct indexed patterns. In particular, counting
a joint walk and spacing pattern introduces no rounding.
-/

namespace PrimeGeometry.Patterns
open PrimeGeometry.Stride PrimeGeometry.OrbitCount

theorem rotate_exact {h M d : Nat} {m : List Nat} (hd : 0 < d)
    (hm : m ∈ exactPatterns h M d) : rot m ∈ exactPatterns h M d := by
  obtain ⟨len, s, spec⟩ := (mem_exactPatterns h M d m hd).mp hm
  have closed := (spec d).mpr (Nat.dvd_refl d)
  refine (mem_exactPatterns h M d _ hd).mpr
    ⟨(rot_length m).trans len, (rot_sum m).trans s, fun k => ?_⟩
  exact (return_shift rot m closed (i := 1) hd k).trans (spec k)

/-- Indexed patterns of least period d come in groups of size d. -/
theorem exact_dvd (h M d : Nat) (hh : 0 < h) (hd : 0 < d) :
    d ∣ indexedCount h M d := by
  obtain ⟨reps, _, _, size, _⟩ :=
    orbit_count rot (exactPatterns h M d) d (exactPatterns_nodup h M d)
      (fun _ hm => rotate_exact hd hm) hd
      (fun m hm => ((mem_exactPatterns h M d m hd).mp hm).2.2)
  rw [indexedCount_all h M d hh, size]
  exact Nat.dvd_mul_left d reps.length

/-- The multiplicity L*N_d/lcm(L,d) is an integer, even if N_d is zero. -/
theorem copies_dvd (h M d L : Nat) (hh : 0 < h) (hd : 0 < d) :
    Nat.lcm L d ∣ L * indexedCount h M d :=
  Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left_of_dvd (exact_dvd h M d hh hd) L)

/-- Putting every extra mark in the first gap gives a pattern at every
    positive width, including when the layer needs no extra marks. -/
theorem has_pattern (h M : Nat) (hh : 0 < h) :
    ∃ d, d ∣ h ∧ 0 < indexedCount h M d := by
  let m := M :: List.replicate (h-1) 0
  have len : m.length = h := by simp [m, Nat.sub_add_cancel hh]
  have s : m.sum = M := by simp [m, List.sum_replicate_nat]
  obtain ⟨d, hd, div, spec⟩ := exists_period m (by rwa [len])
  rw [len] at div
  refine ⟨d, div, ?_⟩
  rw [indexedCount_eq h M d hh div]
  exact List.length_pos_of_mem ((mem_exactPatterns h M d m hd).mpr ⟨len, s, spec⟩)

end PrimeGeometry.Patterns
