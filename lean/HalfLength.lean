import SquareOffsets

/-!
# A long square run with a prescribed triple of congruent offsets

Use one horizontal cost a, some unit raises and a possible repeat of 1.
For k ≥ 128 the construction works for every odd p in (k,2k+1].
The statement concerns offsets and run length. See HALF.md for the
connection to the least local period.
-/
namespace PrimeGeometry.Squares

private theorem choose_raise {k B : Nat} (large : 128 ≤ k) (small : B ≤ 2*k) :
    ∃ i a : Nat, 1 ≤ i ∧ i < a ∧ 2*a+2 ≤ k ∧ i^2 + 1 = B + 2*a := by
  let s := (B+2).sqrt
  have low : s*s ≤ B+2 := Nat.sqrt_le _
  have high : B+2 < (s+1)*(s+1) := Nat.lt_succ_sqrt _
  have fit : 8*s ≤ k+8 := by
    apply Classical.byContradiction
    intro no
    have bound := Nat.mul_le_mul (show k+8 ≤ 8*s by omega) (show k+8 ≤ 8*s by omega)
    have size := Nat.mul_le_mul_right k large
    have left : (k+8)*(k+8) = k*k + 16*k + 64 := by grind
    have right : (8*s)*(8*s) = 64*(s*s) := by grind
    omega
  obtain ⟨i,lo,hi,parity⟩ : ∃ i : Nat, s+2 ≤ i ∧ i ≤ s+3 ∧ (i^2+1)%2 = B%2 := by
    by_cases eq : ((s+2)^2+1)%2 = B%2
    · exact ⟨s+2, by omega, by omega, eq⟩
    · have : (s+3)^2 = (s+2)^2 + 2*s + 5 := by grind
      exact ⟨s+3, by omega, by omega, by omega⟩
  have h1 := Nat.mul_le_mul (show s+1 ≤ i-1 by omega) (show s+1 ≤ i-1 by omega)
  have id : (i-1)*(i-1) + 2*i = i^2+1 := by
    cases i with
    | zero => omega
    | succ i => rw [Nat.succ_sub_one]; grind
  have h2 := Nat.pow_le_pow_left hi 2
  have id2 : (s+3)^2 = s*s+6*s+9 := by grind
  exact ⟨i, (i^2+1-B)/2, by omega, by omega, by omega, by omega⟩

private theorem ones_sum (n : Nat) : (List.replicate n 1).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih]; omega

/-- Geometry of the three hits. The last two offsets differ by p,
and the first is separated from both by at least one intervening index. -/
theorem half_triple {k r p : Nat} (large : 128 ≤ k) (extra : k ≤ 2*r) (fit : r ≤ k)
    (above : k < p) (below : p ≤ 2*k+1) (odd : p%2 = 1) :
    ∃ (h v : List Nat) (i j l u : Nat),
      h.sum+v.sum = r ∧ i+1 < j ∧ j < k ∧
      offset k h v i % p = offset k h v j % p ∧
      offset k h v j = p + offset k h v (j+1) ∧
      Arc k h v l u ∧ (k+1)/2 ≤ u+1-l := by
  obtain ⟨j,t,tiny,bound,space,edge,ends⟩ :
      ∃ j t : Nat, t ≤ 1 ∧ j < k ∧ k ≤ 2*j ∧ p = 2*j+1+2*t ∧ (t = 0 ∨ j+1 = k) := by
    by_cases last : p = 2*k+1
    · exact ⟨k-1,1, by omega, by omega, by omega, by omega, by omega⟩
    exact ⟨p/2,0, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨i,a,pos,lt,size,formula⟩ :=
    choose_raise large (show j^2%p ≤ 2*k by have := Nat.mod_lt (j^2) (by omega : 0 < p); omega)
  let h := a :: List.replicate (r-a-t) 1
  have total : h.sum+[t].sum = r := by
    simp only [h, List.sum_cons, ones_sum, List.sum_nil]
    omega
  have cost : h.sum+[t].sum ≤ k := by omega
  have alignedAll (z : Nat) (hz : a ≤ z) (endz : z ≤ k-t) :
      offset k h [t] z + z^2 = k^2 + 2*[t].sum := by
    apply (offset_aligned cost (by omega)).mpr
    apply (aligned_iff cost).mpr
    simp only [h, List.forall_mem_singleton, List.forall_mem_cons]
    exact ⟨⟨hz, fun _ m => by have := List.eq_of_mem_replicate m; omega⟩, by omega⟩
  have arc : Arc k h [t] a (k-t) :=
    ⟨by omega, by omega, 0, k^2+2*[t].sum, fun z hz endz => by
      simpa using alignedAll z hz endz⟩
  have first := offset_identity cost (show i ≤ k by omega)
  have zero := (upper_zero i (List.replicate (r-a-t) 1)).mpr (by
    intro b hb
    have := List.eq_of_mem_replicate hb
    omega)
  rw [show upper i h = 2*a-1 by simp [h, upper, lt, zero],
      (lower_zero k i [t]).mpr (by simp; omega)] at first
  have second := alignedAll j (by omega) (by omega)
  have eq : offset k h [t] i + j^2%p = offset k h [t] j + j^2 := by omega
  have residues : offset k h [t] i % p = offset k h [t] j % p := by
    have raw : offset k h [t] i = offset k h [t] j + p*(j^2/p) := by
      have := Nat.mod_add_div (j^2) p
      omega
    rw [raw, Nat.add_mul_mod_self_left]
  have last := offset_identity cost (show j+1 ≤ k by omega)
  have uz := (upper_zero (j+1) h).mpr (by
    simp only [h, List.forall_mem_cons]
    exact ⟨by omega, fun _ m => by have := List.eq_of_mem_replicate m; omega⟩)
  rw [uz, lower, lower] at last
  have sq : (j+1)^2 = j^2+2*j+1 := by grind
  refine ⟨h,[t],i,j,a,k-t,total,by omega,bound,residues,?_,arc,by omega⟩
  omega

/-- S is the sum of the other valuations. Omitting the distinguished
entry saves an additional A. Keeping it can save up to B elsewhere.
After reaching depth F the remaining gain is capped by B-A-F. -/
theorem excess_identity {S A B F : Nat} (fits : B ≤ S)
    (base : A ≤ S) (t : Nat) :
    min (S-A) (S+F+t-B) =
    min (S-A) (S+F-B) + min t (B-A-F) := by omega

/-- A step cannot beat the distance cap when the smaller endpoint
valuation is absorbed by the size gap. -/
theorem triple_needs_step {u v g A F : Nat} (left : u ≤ F) (right : v ≤ F)
    (extra : F + g + A < u+v) : g < min u v := by omega

/-- For a prescribed distance P near the square of index j,
the same raise places two entries exactly P apart if B = j²-P. -/
theorem prescribed_distance {k j P : Nat} (large : 128 ≤ k) (top : k ≤ 2*j)
    (below : P ≤ j^2) (near : j^2 ≤ P+2*k) :
    ∃ i a : Nat, 1 ≤ i ∧ i < a ∧ a < j ∧ 2*a+2 ≤ k ∧
      j^2 + 2*a = P+i^2+1 := by
  obtain ⟨i,a,pos,lt,size,eq⟩ := choose_raise large (show j^2-P ≤ 2*k by omega)
  exact ⟨i,a,pos,lt,by omega,size,by omega⟩

namespace SixtyFour

def offsets := (List.range 11).map (offset 10 [5] [1,1,1,1])

def divisor (n : Nat) : Nat :=
  let terms := offsets.map fun x => n-x
  let products := (List.range 10).map fun i =>
    (size 10 [5] i - size 10 [5] (i+1)) *
      (terms.take i).prod * (terms.drop (i+2)).prod
  products.foldl Nat.gcd terms.tail.prod

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

/-- The two rows of the diagram, using the full integer gcd. -/
theorem two_widths :
    offsets = [117,116,113,108,101,83,72,59,44,27,0] ∧
    3^11 ∣ divisor 2295 ∧ ¬ 3^12 ∣ divisor 2295 ∧
    3^10 ∣ divisor (2295+729) ∧ ¬ 3^11 ∣ divisor (2295+729) := by
  decide +kernel

end SixtyFour

end PrimeGeometry.Squares
