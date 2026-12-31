import GrowthRaw

/-!
# Congruent widths in the full-spacing recurrence

For a fixed list of column heights, the unnormalised visit statistics
preserve congruence once all the width subtractions are exact. A common
multiple of the accumulated divisors then suffices to identify the next
gcd, even though the previous divisor has already been removed.
-/

namespace PrimeGeometry.Layers

private theorem add_residue {a b c d k : Nat}
    (ha : a % k = b % k) (hc : c % k = d % k) :
    (a + c) % k = (b + d) % k := by
  rw [Nat.add_mod, ha, hc, ← Nat.add_mod]

private theorem mul_residue {a b c d k : Nat}
    (ha : a % k = b % k) (hc : c % k = d % k) :
    (a * c) % k = (b * d) % k := by
  rw [Nat.mul_mod, ha, hc, ← Nat.mul_mod]

private theorem raw_pair_mod {n m k : Nat} (cs : List Nat)
    (hn : 2*cs.sum ≤ n) (hm : 2*cs.sum ≤ m) (e : n % k = m % k) :
    (raw n cs).1 % k = (raw m cs).1 % k ∧ (raw n cs).2 % k = (raw m cs).2 % k := by
  induction cs generalizing n m with
  | nil => exact ⟨rfl, rfl⟩
  | cons H cs ih =>
    rw [List.sum_cons] at hn hm
    have w : (n+1-2*H) % k = (m+1-2*H) % k := by
      obtain ⟨p,q,eq⟩ := Nat.mod_eq_mod_iff.mp e
      exact Nat.mod_eq_mod_iff.mpr ⟨p, q, by omega⟩
    obtain ⟨len,des⟩ := ih (by omega) (by omega) w
    have z : (if H - cs.headD 0 = 0 then 1 else n+1-2*H) % k =
        (if H - cs.headD 0 = 0 then 1 else m+1-2*H) % k := by
      split
      · rfl
      · exact w
    simp only [raw]
    have mark := add_residue (mul_residue z des) (mul_residue (a := H-cs.headD 0) rfl len)
    exact ⟨add_residue (mul_residue z len) (mul_residue rfl mark), mark⟩

/-- The raw visit length at large enough widths depends modulo k only on the width modulo k. -/
theorem raw_mod {n m k : Nat} (cs : List Nat) (hn : 2*cs.sum ≤ n) (hm : 2*cs.sum ≤ m)
    (e : n % k = m % k) : (raw n cs).1 % k = (raw m cs).1 % k :=
  (raw_pair_mod cs hn hm e).1

private theorem transfer_dvd {a b g B : Nat} (h : a % B = b % B)
    (gB : g ∣ B) (ga : g ∣ a) : g ∣ b := by
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd b gB, ← h,
      Nat.mod_mod_of_dvd a gB, Nat.mod_eq_zero_of_dvd ga]

/-- If both gcds divide a common modulus, residues of both arguments determine the gcd. -/
theorem bounded_gcd_eq {a b x y B : Nat} (ea : a % B = b % B) (ex : x % B = y % B)
    (ha : Nat.gcd a x ∣ B) (hb : Nat.gcd b y ∣ B) : Nat.gcd a x = Nat.gcd b y := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (transfer_dvd ea ha (Nat.gcd_dvd_left _ _))
      (transfer_dvd ex ha (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (transfer_dvd ea.symm hb (Nat.gcd_dvd_left _ _))
      (transfer_dvd ex.symm hb (Nat.gcd_dvd_right _ _))

/-- Absorb the preceding divisor d into the width before comparing the raw lengths. -/
theorem gcd_step_mod {a b x y d B : Nat} (hd : 0 < d) (dx : d ∣ x) (dy : d ∣ y)
    (ea : a % B = b % B) (ex : x % B = y % B)
    (ha : d * Nat.gcd a (x / d) ∣ B) (hb : d * Nat.gcd b (y / d) ∣ B) :
    Nat.gcd a (x / d) = Nat.gcd b (y / d) := by
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' dx] at ha ⊢
  rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' dy] at hb ⊢
  exact bounded_gcd_eq (mul_residue rfl ea) ex ha hb

end PrimeGeometry.Layers
