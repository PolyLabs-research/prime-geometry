import SquareOffsets

/-!
# The first loss at 44404

Numerical sieves in the written exclusion, the two actual lists at the
threshold, their offset triples, and the obstruction to a long arc.
The all-budget search and the period deductions are separate.
-/

namespace PrimeGeometry.Squares.FirstCutoff

/-- For a given endpoint, list all possible indices and corrections
    when the positive distance must be a multiple of 19683.
    The correction interval is much shorter than the modulus. -/
def ends (b lo hi : Nat) :=
  (List.range b).filterMap fun i =>
    let c := (i^2 + 5*19683 - b^2) % 19683
    if lo ≤ c ∧ c ≤ hi then some (i,c) else none

def middle (b : Nat) :=
  (List.range 298).filterMap fun i =>
    if i^2 ≤ b^2+59049 ∧ b^2+59049 ≤ i^2+302 then
      some (i,b^2+59049-i^2) else none

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem sieve :
    middle 121 = [(271,249)] ∧ middle 122 = [] ∧
    ends 295 0 26 = [] ∧ ends 296 0 166 = [(95,141),(220,150)] ∧
    ends 297 136 302 = [] := by decide +kernel

theorem runs :
    Arc 297 [125] [26] 125 271 ∧
    (∀ l u, Arc 297 [125] [26] l u → u+1-l ≤ 147) ∧
    Arc 297 [125,1,1] [24] 125 273 := by
  have cost : [125].sum + [26].sum ≤ 297 := by decide
  refine ⟨(arc_iff cost).mpr ?_, ?_, (arc_iff (by decide)).mpr ?_⟩
  · refine ⟨by decide,by decide,0,?_⟩
    intro i lo hi
    simp [gap,jump,copies,show 125 ≠ i+1 by omega,show ¬ 297 ≤ i+26 by omega]
  · intro l u arc
    have run := (arc_iff cost).mp arc
    have := single_breaks (by decide) run
    have := run.2.1
    omega
  · refine ⟨by decide,by decide,0,?_⟩
    intro i lo hi
    simp [gap,jump,copies,show 125 ≠ i+1 by omega,show i ≠ 0 by omega,
          show ¬ 297 ≤ i+24 by omega]

private theorem at_index {h v : List Nat} {i x : Nat}
    (cost : h.sum+v.sum ≤ 297) (hi : i ≤ 297)
    (eq : x + i^2 + lower 297 i v = 297^2 + 2*v.sum + upper i h) :
    offset 297 h v i = x := by
  have := offset_identity cost hi
  omega

theorem triples :
    (rows 297 [125] [26]).sum = 44404 ∧ (rows 297 [125,1,1] [24]).sum = 44404 ∧
    offset 297 [125] [26] 121 = 73869 ∧ offset 297 [125] [26] 122 = 73626 ∧
    offset 297 [125] [26] 270 = 15361 ∧ offset 297 [125] [26] 271 = 14820 ∧
    offset 297 [125] [26] 272 = 14275 ∧
    offset 297 [125,1,1] [24] 121 = 73865 ∧ offset 297 [125,1,1] [24] 122 = 73622 ∧
    offset 297 [125,1,1] [24] 270 = 15357 ∧ offset 297 [125,1,1] [24] 271 = 14816 ∧
    offset 297 [125,1,1] [24] 272 = 14273 := by
  have x := budget (k := 297) (h := [125]) (v := [26]) (by decide)
  have y := budget (k := 297) (h := [125,1,1]) (v := [24]) (by decide)
  simp only [List.sum_cons,List.sum_nil] at x y
  refine ⟨by omega,by omega,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> exact at_index (by decide) (by decide) (by decide)

theorem valuations :
    73869-14820 = 73865-14816 ∧ 73869-14820 = 3^10 ∧
    73626-14820 = 73622-14816 ∧ 3^5 ∣ 73626-14820 ∧ ¬ 3^6 ∣ 73626-14820 ∧
    ¬ 3 ∣ 541 ∧ ¬ 3 ∣ 545 ∧ 3 ∣ 543 ∧ ¬ 9 ∣ 543 := by decide

end PrimeGeometry.Squares.FirstCutoff
