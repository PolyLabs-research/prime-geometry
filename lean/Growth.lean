import GrowthSharp
import GrowthDegree
import GrowthWitness
import GrowthBlocks

/-!
# The growth exponent of the longest first return

Write r for the number of strict drops of a column list, including the
last drop to zero. For every realized family at fixed budget b, the first
return in turns is between constant multiples of n^r, uniformly for n ≥ 4b.
The maximum r is the largest k with k(k+1)/2 ≤ b.

The proof uses only natural numbers. In particular the bounds hold at
every sufficiently large width, including widths with large common divisors.
-/

namespace PrimeGeometry.Layers

/-- Each multiplier in the scale divides the corresponding reduced width. -/
private theorem multiplier_dvd {h L d : Nat} (hl : 0 < L) (hd : d ∣ h) :
    Nat.lcm L d / L ∣ h := by
  apply Nat.dvd_of_mul_dvd_mul_left hl
  rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left L d)]
  exact Nat.dvd_trans (Nat.lcm_dvd_mul L d) (Nat.mul_dvd_mul_left _ hd)

/-- The overlap of an earlier width N with the entire scale is bounded
    independently of N. At each step gcd(N,h) divides the positive
    difference N-h. The remaining budget pays for all such differences. -/
theorem scale_gcd_bound (b N n : Nat) (a : Label) (ha : Valid n a)
    (above : n ≤ N) (room : N + 2*(columns a).sum ≤ n + 2*b) :
    Nat.gcd N (scale n a) ≤ (2*b+1) ^ (columns a).sum := by
  induction a generalizing n with
  | nil => simp [scale, columns]
  | cons p a ih =>
    obtain ⟨H,d⟩ := p
    obtain ⟨high,fit,_,dv,tail⟩ := ha
    let h := n+1-2*H
    let L := (census h a).period
    let z := Nat.lcm L d / L
    change N + 2*(H + (columns a).sum) ≤ n + 2*b at room
    have lt : h < n := by unfold h; omega
    have old := ih h tail (by omega) (by unfold h; omega)
    have dz : z ∣ h := multiplier_dvd (census_pos _ _ tail) dv
    have small : Nat.gcd N z ≤ 2*b+1 := by
      have divides := Nat.dvd_sub (Nat.gcd_dvd_left N z)
        (Nat.dvd_trans (Nat.gcd_dvd_right N z) dz)
      have le := Nat.le_of_dvd (show 0 < N-h by omega) divides
      unfold h at le
      omega
    have pn : 0 < N := by omega
    have pg := Nat.mul_pos (Nat.gcd_pos_of_pos_left (scale h a) pn)
      (Nat.gcd_pos_of_pos_left z pn)
    change Nat.gcd N (scale h a * z) ≤ (2*b+1)^(H + (columns a).sum)
    refine Nat.le_trans (Nat.le_of_dvd pg (Nat.gcd_mul_right_dvd_mul_gcd _ _ _)) ?_
    rw [Nat.add_comm H, Nat.pow_add]
    exact Nat.mul_le_mul old (Nat.le_trans small
      (by simpa using Nat.pow_le_pow_right (show 0 < 2*b+1 by omega) high))

/-- A deliberately coarse constant, depending only on the budget. -/
def cost (b : Nat) := 2 * ((2*b+1)^b * (2*b+1))

/-- If there is a positive number of extras, the width h divides
    M * D * z. Here D is the inner scale and z the new multiplier.
    Bounded overlap with D forces z to be at least a constant times N. -/
private theorem active_cost {N b h M D z : Nat}
    (half : N ≤ 2*h) (hh : 0 < h) (hm : 0 < M) (cap : M ≤ 2*b+1)
    (bound : Nat.gcd h D ≤ (2*b+1)^b) (hz : 0 < z)
    (dv : h ∣ M * (D*z)) : N ≤ cost b * z := by
  rw [← Nat.mul_assoc, Nat.mul_comm M, Nat.mul_assoc] at dv
  have reduced := Nat.dvd_gcd_mul_iff_dvd_mul.mpr dv
  have le := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left D hh)
    (Nat.mul_pos hm hz)) reduced
  rw [← Nat.mul_assoc] at le
  have upper := Nat.le_trans le (Nat.mul_le_mul_right _ (Nat.mul_le_mul bound cap))
  rw [cost, Nat.mul_assoc 2]
  exact Nat.le_trans half (Nat.mul_le_mul_left 2 upper)

private theorem scale_lower (b N n : Nat) (a : Label) (ha : Valid n a)
    (pos : 0 < (census n a).cycles) (large : 4*b ≤ N) (above : n ≤ N)
    (room : N + 2*(columns a).sum ≤ n + 2*b) :
    N ^ degree a ≤ cost b ^ degree a * scale n a := by
  induction a generalizing n with
  | nil => simp [degree,scale]
  | cons p a ih =>
    obtain ⟨H,d⟩ := p
    have divides := scale_width n H d a ha pos
    obtain ⟨high,fit,_,dv,tail⟩ := ha
    let h := n+1-2*H
    let L := (census h a).period
    let z := Nat.lcm L d / L
    change N + 2*(H+(columns a).sum) ≤ n + 2*b at room
    have earlier : h < n := by unfold h; omega
    have work := ih h tail (shorter_cycles _ _ _ _ pos) (by omega) (by unfold h; omega)
    have hh : 0 < h := Nat.sub_pos_of_lt fit
    have hp : 0 < L := census_pos h a tail
    have joint := Nat.lcm_pos hp (Nat.pos_of_dvd_of_pos dv hh)
    have hz : 0 < z := Nat.div_pos (Nat.le_of_dvd joint (Nat.dvd_lcm_left _ _)) hp
    have step : N ^ (if top a < H then 1 else 0) ≤
        cost b ^ (if top a < H then 1 else 0) * z := by
      split
      next active =>
        rw [Nat.pow_one,Nat.pow_one]
        have bound := scale_gcd_bound b h h a tail (Nat.le_refl _) (by omega)
        have le := Nat.pow_le_pow_right (show 0 < 2*b+1 by omega)
          (show (columns a).sum ≤ b by omega)
        exact active_cost (by unfold h; omega) hh (Nat.sub_pos_of_lt active)
          (by omega) (Nat.le_trans bound le) hz divides
      next => simp; omega
    rw [degree, Nat.pow_add, Nat.pow_add, scale]
    refine Nat.le_trans (Nat.mul_le_mul work step) (Nat.le_of_eq ?_)
    change (_ * _) * (_ * z) = _ * (scale h a * z)
    ac_rfl

def loss (b r : Nat) := cost b ^ r * (2*b+1)^b

/-- The same exponent works for every attainable spacing of a partition.
    Both bounds are uniform in n and in the label at the given budget. -/
theorem family_growth (n b : Nat) (a : Label) (valid : Valid n a)
    (pos : 0 < (census n a).cycles) (sum : (columns a).sum = b) (large : 4*b ≤ n) :
    n ^ degree a ≤ loss b (degree a) * turnPeriod n (census n a) ∧
    n * turnPeriod n (census n a) ≤ (n + a.length) * n ^ degree a := by
  have lower := scale_lower b n n a valid pos large (Nat.le_refl _) (by simp [sum])
  have ov := scale_gcd_bound b n n a valid (Nat.le_refl _) (by simp [sum])
  rw [sum] at ov
  let L := (census n a).period
  let g := Nat.gcd n L
  have dv : g ∣ Nat.gcd n (scale n a) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (scale_stride _ _ valid pos)
  have hn := (family_count n a valid).width
  have le := Nat.le_trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn) dv) ov
  have small : scale n a ≤ (2*b+1)^b * turnPeriod n (census n a) := by
    have bound := (scale_spec n a valid pos).2.1
    refine Nat.le_trans bound (Nat.le_trans ?_ (Nat.mul_le_mul_right _ le))
    exact Nat.le_of_eq (Nat.mul_div_cancel' (Nat.gcd_dvd_right n L)).symm
  rw [loss,Nat.mul_assoc]
  exact ⟨Nat.le_trans lower (Nat.mul_le_mul_left _ small),
    sharp_period n a valid pos⟩

/-- The maximum is taken over the least positive periods of legal words
    under the original turn function. -/
def Longest (n b T : Nat) :=
  (∃ w ∈ Examples.starts n b, Exact b T w) ∧
  ∀ t, (∃ w ∈ Examples.starts n b, Exact b t w) → t ≤ T

private theorem has_max (P : Nat → Prop) (B : Nat) (nonempty : ∃ t, P t)
    (bound : ∀ t, P t → t ≤ B) : ∃ T, P T ∧ ∀ t, P t → t ≤ T := by
  induction B with
  | zero =>
    obtain ⟨t,h⟩ := nonempty
    exact ⟨t,h,fun i hi => Nat.le_trans (bound i hi) (Nat.zero_le _)⟩
  | succ B ih =>
    by_cases h : P (B+1)
    · exact ⟨_,h,bound⟩
    · exact ih fun t ht => Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (bound t ht)
        (fun e => h ((congrArg P e).mp ht)))

/-- For k(k+1)/2 ≤ b < (k+1)(k+2)/2 the longest return is Θ_b(n^k).
    This includes the all-low, zero-budget case with k = 0. -/
theorem longest_growth (n b k : Nat) (hn : 0 < n) (large : 4*b ≤ n)
    (lo : k*(k+1) ≤ 2*b) (hi : 2*b < (k+1)*(k+2)) :
    ∃ T, Longest n b T ∧ n^k ≤ loss b k * T ∧ n*T ≤ (n+b)*n^k := by
  obtain ⟨a,valid,sum,deg,pos⟩ := high_degree n b k hn (by omega) lo hi
  have hit := label_witness n a valid pos
  rw [sum] at hit
  have lower := (family_growth n b a valid pos sum large).1
  rw [deg] at lower
  let P (t : Nat) := ∃ w ∈ Examples.starts n b, Exact b t w
  have bound : ∀ t, P t → n*t ≤ (n+b)*n^k := by
    rintro t ⟨w,hw,ht⟩
    exact sharp_upper n b k t hn (by omega) hi hw ht
  obtain ⟨T,ht,maximal⟩ := has_max P _ ⟨_,hit⟩
    (fun t ht => Nat.le_trans (Nat.le_mul_of_pos_left t hn) (bound t ht))
  exact ⟨T, ⟨ht,maximal⟩, Nat.le_trans lower
    (Nat.mul_le_mul_left _ (maximal _ hit)), bound T ht⟩

end PrimeGeometry.Layers
