import SevenForms
import SevenCompare
import SevenOthers
import SevenDivisors

/-!
# From 21 pairs the smaller divisor chooses the winner

Neither cubic partition wins permanently. The same partition can return
to first place with a different divisor in the second half of a period.
-/

namespace PrimeGeometry.Layers

def sevenWinner (n : Nat) := if denA n < denB n then csA else csB

private theorem seven_periods (n : Nat) (hn : 21 ≤ n) :
    sevenA n = fullPeriod n csA ∧ sevenB n = fullPeriod n csB := by
  exact ⟨Nat.div_eq_of_eq_mul_right (denA_pos n) (seven_formA n (by omega)).symm,
    Nat.div_eq_of_eq_mul_right (denB_pos n) (seven_formB n (by omega)).symm⟩

/-- At two widths the uniform upper bound for the thirteen lower-degree
    partitions is too generous. Compare those partitions individually. -/
private theorem close_calls (n : Nat) (cs : List Nat) (p : Partition cs) (sum : cs.sum = 7)
    (a : cs ≠ csA) (b : cs ≠ csB) (e : n = 35 ∨ n = 110) :
    fullPeriod n cs < sevenMax n := by
  have cap : cs.headD 0 ≤ 7 := by cases cs <;> simp at sum ⊢ <;> omega
  have mem := (mem_partitions 7 7 cs).mpr ⟨p,sum,cap⟩
  have check : (partitions 7 7).all (fun ys => ys == csA || ys == csB ||
    (fullPeriod 35 ys < sevenMax 35 && fullPeriod 110 ys < sevenMax 110)) = true :=
      by decide +kernel
  have both : fullPeriod 35 cs < sevenMax 35 ∧ fullPeriod 110 cs < sevenMax 110 := by
    simpa [a,b] using List.all_eq_true.mp check cs mem
  rcases e with rfl|rfl
  · exact both.1
  · exact both.2

/-- The winning column partition is unique. -/
theorem seven_winner (n : Nat) (hn : 21 ≤ n) :
    fullPeriod n (sevenWinner n) = sevenMax n ∧
    ∀ cs, Partition cs → cs.sum = 7 → cs ≠ sevenWinner n → fullPeriod n cs < sevenMax n := by
  obtain ⟨a,b⟩ := seven_periods n hn
  obtain ⟨sep,small⟩ := seven_dens n (by omega)
  obtain ⟨better,rest⟩ := compare_seven n hn (by rw [a,seven_formA n (by omega)])
    (by rw [b,seven_formB n (by omega)]) sep small
  refine ⟨by unfold sevenMax sevenWinner; split <;> simp only [a,b],?_⟩
  intro cs p sum other
  by_cases ha : cs = csA
  · subst cs
    rw [← a]
    unfold sevenWinner at other
    unfold sevenMax
    split at better <;> simp_all only [↓reduceIte,ne_eq,not_true_eq_false]
  by_cases hb : cs = csB
  · subst cs
    rw [← b]
    unfold sevenWinner at other
    unfold sevenMax
    split at better <;> simp_all only [↓reduceIte,ne_eq,not_true_eq_false]
  by_cases exceptional : n = 35 ∨ n = 110
  · exact close_calls n cs p sum ha hb exceptional
  exact Nat.lt_of_le_of_lt (seven_others n cs p sum hn ha hb) (rest (by omega) (by omega))

/-- The exact maximum for the original walk from 21 pairs onwards. -/
theorem seven_longest (n : Nat) (hn : 21 ≤ n) : Longest n 7 (sevenMax n) := by
  obtain ⟨eq,unique⟩ := seven_winner n hn
  refine search_longest _ _ _ (by omega) (by omega) ?_
    ⟨sevenWinner n,?_,?_,eq⟩
  · intro cs p sum
    by_cases e : cs = sevenWinner n
    · rw [e]; exact Nat.le_of_eq eq
    exact Nat.le_of_lt (unique cs p sum e)
  · unfold sevenWinner; split <;> simp [Partition,csA,csB]
  · unfold sevenWinner; split <;> rfl

/-- The change at 20 is followed by infinitely many switches. -/
theorem seven_switches (k : Nat) :
    sevenWinner (21+2200*k) = csA ∧ sevenWinner (24+2200*k) = csB := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
    unfold sevenWinner at *
    rw [(seven_repeat _ (by omega)).1,(seven_repeat _ (by omega)).2,
        (seven_repeat _ (by omega)).1,(seven_repeat _ (by omega)).2]
    exact ih

end PrimeGeometry.Layers
