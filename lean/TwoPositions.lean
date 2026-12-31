import Exposure
import SquareOffsets

/-!
# Two comparisons for the wider range in RANGE.md

The first concerns an upper gap next to a shared offset. The second
counts the extra factors left in a product after one omission.
-/

namespace PrimeGeometry.Squares

/-- Consecutive centres share an entire step exactly up to r = k-2.
The index i is measured from the beginning of each list. -/
theorem two_positions {k r v : Nat} (cost : r ≤ k) (lt : v < r) :
    (∃ i, (atCentre k (r-v) v i ∧ atCentre k (r-(v+1)) (v+1) i) ∧
      (atCentre k (r-v) v (i+1) ∧ atCentre k (r-(v+1)) (v+1) (i+1))) ↔
      r+2 ≤ k := by
  simp only [pair_overlap cost (Nat.le_succ v) lt]
  constructor
  · rintro ⟨i, h⟩
    omega
  · intro space
    exact ⟨r-v, by omega⟩

/-- A block ending at weight m has the stated deficit from m times
its total multiplicity. Each entry stores (distance to end, multiplicity). -/
def blockTotal (m : Nat) (xs : List (Nat × Nat)) :=
  (xs.map fun x => (m - 2*x.1)*x.2).sum

def multiplicity (xs : List (Nat × Nat)) := (xs.map Prod.snd).sum

def deficit (xs : List (Nat × Nat)) :=
  (xs.map fun x => 2*x.1*x.2).sum

theorem block_identity (m : Nat) (xs : List (Nat × Nat))
    (fit : ∀ x ∈ xs, 2*x.1 ≤ m) :
    blockTotal m xs + deficit xs = m * multiplicity xs := by
  induction xs with
  | nil => simp [blockTotal,deficit,multiplicity]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at fit
    have h := ih fit.2
    have single : (m - 2*x.1)*x.2 + 2*x.1*x.2 = m*x.2 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel fit.1]
    unfold blockTotal deficit multiplicity at *
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

/-- The first different gap cannot skip a whole block and land on an
earlier offset if the deficit lies strictly between zero and one step. -/
theorem no_skipping {m : Nat} {xs : List (Nat × Nat)}
    (fit : ∀ x ∈ xs, 2*x.1 ≤ m)
    (positive : 0 < deficit xs) (short : deficit xs < m) (g : Nat) :
    m*g ≠ blockTotal m xs := by
  intro eq
  have id := block_identity m xs fit
  have step : g < multiplicity xs := Nat.lt_of_mul_lt_mul_left (by omega : m*g < m*multiplicity xs)
  have bound := Nat.mul_le_mul_left m (show g+1 ≤ multiplicity xs from step)
  rw [Nat.mul_succ] at bound
  omega

/-- Bound the deficit of an entire block by its largest distance times
twice the total multiplicity. -/
theorem deficit_bound (d : Nat) (xs : List (Nat × Nat))
    (le : ∀ x ∈ xs, x.1 ≤ d) : deficit xs ≤ 2*d*multiplicity xs := by
  induction xs with
  | nil => simp [deficit, multiplicity]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at le
    have tail := ih le.2
    have head := Nat.mul_le_mul_right x.2 (Nat.mul_le_mul_left 2 le.1)
    unfold deficit multiplicity at *
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

/-- Sufficient numerical test for the first differing gap. -/
theorem short_block {m d : Nat} {xs : List (Nat × Nat)}
    (le : ∀ x ∈ xs, x.1 ≤ d) (fits : 2*d ≤ m)
    (positive : 0 < deficit xs) (small : 2*d*multiplicity xs < m)
    (g : Nat) : m*g ≠ blockTotal m xs :=
  no_skipping (fun x hx => Nat.le_trans (Nat.mul_le_mul_left 2 (le x hx)) fits)
    positive (Nat.lt_of_le_of_lt (deficit_bound d xs le) small) g

end PrimeGeometry.Squares

namespace PrimeGeometry.Layers

/-- The interior product has exponent S before omitting a best pair
of value D. The rival has h new hits, each of positive valuation.
Its omission either removes at most D in total, or leaves the entire
interior and removes at most two new hits. -/
theorem half_gain {S D h x y : Nat} (target : x+D = S) (hit : 1 ≤ D)
    (rival : S+h ≤ y+D ∨ (S ≤ y ∧ S+h ≤ y+2)) :
    2*x+h ≤ 2*y := by omega

/-- At the primes where both interior lists agree, any product
omitting only interior entries, or one boundary guard and an
interior entry, saves at most D. In a product omitting other entries
the saved part of the new valuation can be arbitrarily large. -/
theorem half_gain_products {S D h x y : Nat} {ι : Type}
    (target : x+D = S) (hit : 1 ≤ D)
    (products : ι → Nat) (minimum : IsMinimum products y)
    (each : ∀ j, S+h ≤ products j+D ∨ (S ≤ products j ∧ S+h ≤ products j+2)) :
    2*x+h ≤ 2*y := by
  obtain ⟨j,eq⟩ := minimum.1
  exact half_gain target hit (eq ▸ each j)

/-- When using the same omission in both lists, matching entries cancel.
The remaining cost is bounded by the changed target entries and any
difference in omission weights. -/
theorem positional_cost {common extraX extraY cutX cutY weight x y : Nat}
    (old : x + cutX = common + extraX) (new : y + cutY = common + extraY)
    (cut : cutY ≤ cutX + extraY + weight) :
    x ≤ y + extraX + weight := by omega

end PrimeGeometry.Layers
