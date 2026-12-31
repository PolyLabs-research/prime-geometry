import SevenDefs

/-!
# Comparing the two cubics

If the first denominator is smaller, its numerator is already larger.
In the other direction, the denominators differ by a factor of at
least 5/4. From 29 pairs the numerators are closer than that.
-/

namespace PrimeGeometry.Layers

def sevenA (n : Nat) := numA n / denA n
def sevenB (n : Nat) := numB n / denB n
def sevenMax (n : Nat) := if denA n < denB n then sevenA n else sevenB n

theorem denA_pos (n : Nat) : 0 < denA n :=
  Nat.gcd_pos_of_pos_right _ (by omega)

theorem denB_pos (n : Nat) : 0 < denB n :=
  Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (by decide)) (Nat.gcd_pos_of_pos_right _ (by decide))

private theorem numerators (n : Nat) (hn : 29 ≤ n) :
    numB n < numA n ∧ 4 * numA n < 5 * numB n := by
  obtain ⟨x,rfl⟩ : ∃ x, n = x+29 := ⟨n-29,by omega⟩
  have h₁ : 9*(x+29)^2 < (x+29)^3 := by grind
  have h₂ : 14*(x+29)^2 < (x+29)^3 := by grind
  have h₃ : 31*(x+29) + 30 < 5*(x+29)^2 + 2*(x+29) := by grind
  have h₄ : 34*(x+29)^2 < (x+29)^3 + 147*(x+29) + 230 := by grind
  unfold numA numB
  omega

private theorem beats_lower_degrees (n : Nat) (hn : 130 ≤ n) :
    110 * (n^2+7*n) < numB n := by
  unfold numB
  have h : 124*n^2 + 739*n < n^3 + 110 := by
    obtain ⟨x,rfl⟩ : ∃ x, n = x+130 := ⟨n-130,by omega⟩
    grind
  omega

theorem compare_seven (n : Nat) (hn : 21 ≤ n)
    (ea : denA n * sevenA n = numA n) (eb : denB n * sevenB n = numB n)
    (sep : denA n < denB n ∨ (denB n < denA n ∧ 5 * denB n ≤ 4 * denA n))
    (small : min (denA n) (denB n) ≤ 110) :
    (if denA n < denB n then sevenB n < sevenA n else sevenA n < sevenB n) ∧
    (n ≠ 35 → n ≠ 110 → n^2 + 7*n < sevenMax n) := by
  by_cases large : 130 ≤ n
  · obtain ⟨lt,close⟩ := numerators n (by omega)
    have hi := beats_lower_degrees n large
    have below : min (denA n) (denB n) * (n^2 + 7*n) < numB n :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ small) hi
    unfold sevenMax
    split
    next h =>
      rw [Nat.min_eq_left (by omega)] at below
      have win : denA n * sevenB n < denA n * sevenA n :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt h)) (by omega)
      exact ⟨Nat.lt_of_mul_lt_mul_left win,
        fun _ _ => Nat.lt_of_mul_lt_mul_left (a := denA n) (by omega)⟩
    next h =>
      rw [Nat.min_eq_right (by omega)] at below
      have gap : 5 * denB n ≤ 4 * denA n := by omega
      have win : 5 * denB n * sevenA n < 5 * denB n * sevenB n := by
        refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ gap) ?_
        rw [Nat.mul_assoc,Nat.mul_assoc,ea,eb]
        exact close
      exact ⟨Nat.lt_of_mul_lt_mul_left win,
        fun _ _ => Nat.lt_of_mul_lt_mul_left (a := denB n) (by omega)⟩
  · have finite : ∀ i : Fin 109, let m := i.val + 21
        (if denA m < denB m then sevenB m < sevenA m else sevenA m < sevenB m) ∧
        (m ≠ 35 → m ≠ 110 → m^2 + 7*m < sevenMax m) := by decide +kernel
    have h := finite ⟨n-21,by omega⟩
    dsimp only at h
    rw [Nat.sub_add_cancel hn] at h
    exact h

end PrimeGeometry.Layers
