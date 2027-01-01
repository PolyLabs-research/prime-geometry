module

public import ReversalJump

/-!
# Separation of equal quotient drops

Over h rows the drop of the integer quotient differs by less than one
from m²h / (j(j+h)). Two equal drops can persist only over a short
interval compared with the distance to a drop at least u smaller.
-/

@[expose] public section

namespace PrimeGeometry.Layers

/-- Number of quotient boundaries crossed in moving h rows to the right. -/
def quotientDrop (m h j : ℕ) : ℕ := m^2/j - m^2/(j+h)

private noncomputable def slope (m h j : ℕ) : ℝ :=
  (m:ℝ)^2 * h / (j * ((j:ℝ) + h))

private theorem slope_compare (m h j : ℕ) (hj : 1 ≤ j) :
    (quotientDrop m h j : ℝ) ≤ slope m h j + 1 ∧
      slope m h j ≤ (quotientDrop m h j : ℝ) + 1 := by
  have bounds (i : ℕ) (hi : 1 ≤ i) :
      ((m^2/i : ℕ) : ℝ) ≤ (m:ℝ)^2 / i ∧
        (m:ℝ)^2 / i ≤ ((m^2/i : ℕ) : ℝ) + 1 := by
    constructor
    · rw [le_div_iff₀ (by positivity : (0:ℝ) < i)]
      exact_mod_cast Nat.div_mul_le_self (m^2) i
    · rw [div_le_iff₀ (by positivity : (0:ℝ) < i)]
      exact_mod_cast ((Nat.div_lt_iff_lt_mul hi).mp (Nat.lt_succ_self (m^2/i))).le
  have he : slope m h j = (m:ℝ)^2/j - (m:ℝ)^2/((j:ℝ)+h) := by
    unfold slope
    field_simp
    ring
  obtain ⟨ha,hb⟩ := bounds j hj
  obtain ⟨hc,hd⟩ := bounds (j+h) (by omega)
  rw [Nat.cast_add] at hc hd
  rw [he, quotientDrop, Nat.cast_sub (Nat.div_le_div_left (Nat.le_add_right j h) hj)]
  constructor <;> linarith only [ha,hb,hc,hd]

private theorem slope_equal (m h a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (he : quotientDrop m h a = quotientDrop m h b) :
    slope m h b * ((b:ℝ)-a) ≤ 2*(b:ℝ) := by
  have hb := ha.trans hab
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hc : slope m h b * b ≤ slope m h a * a := by
    have hmul (j : ℕ) (hj : 1 ≤ j) :
        slope m h j * j = (m:ℝ)^2*h / ((j:ℝ)+h) := by
      unfold slope
      field_simp
    rw [hmul b hb, hmul a ha]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add_left hab' _)
  have h₁ := (slope_compare m h a ha).2
  rw [he] at h₁
  have h₂ := (slope_compare m h b hb).1
  have h₃ : slope m h a - slope m h b ≤ 2 := by linarith only [h₁,h₂]
  linarith only [hc, hab', mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) a)]

private theorem slope_step (m h b z : ℕ) (hb : 1 ≤ b) (hbz : b ≤ z) :
    (slope m h b - slope m h z) * b ≤ 2*slope m h b*((z:ℝ)-b) := by
  have hz := hb.trans hbz
  have hbz' : (b:ℝ) ≤ z := by exact_mod_cast hbz
  have hf (j : ℕ) (hj : 1 ≤ j) : slope m h j * (j * ((j:ℝ)+h)) = (m:ℝ)^2*h :=
    div_mul_cancel₀ _ (by positivity)
  have he := (hf b hb).trans (hf z hz).symm
  have hc : (b:ℝ)*(z+(b:ℝ)+h) ≤ 2*(z*((z:ℝ)+h)) := by
    calc
      _ ≤ (z:ℝ)*(2*((z:ℝ)+h)) := mul_le_mul hbz'
        (by linarith only [hbz', Nat.cast_nonneg (α := ℝ) h]) (by positivity) (by positivity)
      _ = _ := by ring
  have hu : 0 ≤ slope m h b * ((z:ℝ)-b) :=
    mul_nonneg (by unfold slope; positivity) (sub_nonneg.mpr hbz')
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < z*((z:ℝ)+h))
  linarith only [mul_le_mul_of_nonneg_left hc hu, congrArg (fun x : ℝ => x*b) he]

/-- The real drop is decreasing. The floor errors cannot reverse the
order of two integer drops on the same grid of step u. -/
theorem quotientDrop_mono (m h u a b : ℕ) (hu : 4 ≤ u) (ha : 1 ≤ a)
    (hab : a ≤ b) (hda : u ∣ quotientDrop m h a) (hdb : u ∣ quotientDrop m h b) :
    quotientDrop m h b ≤ quotientDrop m h a := by
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hc : slope m h b ≤ slope m h a := by
    unfold slope
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
  have hc' : (quotientDrop m h b:ℝ) ≤ quotientDrop m h a + 2 := by
    linarith only [hc, (slope_compare m h a ha).2, (slope_compare m h b (ha.trans hab)).1]
  have h' : quotientDrop m h b ≤ quotientDrop m h a + 2 := by exact_mod_cast hc'
  by_contra! ht
  have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) (Nat.dvd_sub hdb hda)
  omega

/-- The width of an equal-drop cluster costs at most 8/u times the
distance to the next cluster with a drop smaller by at least u. -/
theorem quotientDrop_spacing (m h u a b z : ℕ) (hu : 4 ≤ u) (ha : 1 ≤ a)
    (hab : a ≤ b) (hbz : b ≤ z) (he : quotientDrop m h a = quotientDrop m h b)
    (hd : quotientDrop m h z + u ≤ quotientDrop m h b) :
    u*(b-a) ≤ 8*(z-b) := by
  have hb := ha.trans hab
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hbz' : (b:ℝ) ≤ z := by exact_mod_cast hbz
  have hu' : (4:ℝ) ≤ u := by exact_mod_cast hu
  have hd' : (quotientDrop m h z:ℝ) + u ≤ quotientDrop m h b := by exact_mod_cast hd
  have h₁ : (u:ℝ) ≤ 2*(slope m h b - slope m h z) := by
    linarith only [hu', hd', (slope_compare m h b hb).1, (slope_compare m h z (hb.trans hbz)).2]
  have h₂ : (u:ℝ)*b ≤ 4*slope m h b*((z:ℝ)-b) := by
    linarith only [slope_step m h b z hb hbz,
      mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) b)]
  have h₃ : (u:ℝ)*((b:ℝ)-a) ≤ 8*((z:ℝ)-b) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < b)
    linarith only [mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hab'),
      mul_le_mul_of_nonneg_right (slope_equal m h a b ha hab he) (sub_nonneg.mpr hbz')]
  rw [← Nat.cast_sub hab, ← Nat.cast_sub hbz] at h₃
  exact_mod_cast h₃

/-- The last cluster needs no following drop if its value is at least u. -/
theorem quotientDrop_last (m h u a b : ℕ) (hu : 4 ≤ u) (ha : 1 ≤ a)
    (hab : a ≤ b) (he : quotientDrop m h a = quotientDrop m h b)
    (hd : u ≤ quotientDrop m h b) : u*(b-a) ≤ 8*b := by
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hu' : (4:ℝ) ≤ u := by exact_mod_cast hu
  have hd' : (u:ℝ) ≤ quotientDrop m h b := by exact_mod_cast hd
  have h₁ : (u:ℝ) ≤ 2*slope m h b := by
    linarith only [hu', hd', (slope_compare m h b (ha.trans hab)).1]
  have h₂ : (u:ℝ)*((b:ℝ)-a) ≤ 8*(b:ℝ) := by
    linarith only [slope_equal m h a b ha hab he, Nat.cast_nonneg (α := ℝ) b,
      mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hab')]
  rw [← Nat.cast_sub hab] at h₂
  exact_mod_cast h₂

/-- At or beyond row m/u, the drop is at most the maximal real drop
in h steps there plus one unit of rounding error. -/
theorem quotientDrop_range (m h u a : ℕ) (ha : 1 ≤ a) (hl : m ≤ a*u) :
    quotientDrop m h a ≤ h*u^2+1 := by
  have hl' : (m:ℝ) ≤ a*(u:ℝ) := by exact_mod_cast hl
  have hc : slope m h a ≤ (h:ℝ)*u^2 := by
    unfold slope
    rw [div_le_iff₀ (by positivity : (0:ℝ) < a*((a:ℝ)+h))]
    calc
      _ ≤ ((a:ℝ)*u)^2*h := by gcongr
      _ = (h:ℝ)*u^2*(a*(a:ℝ)) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  exact_mod_cast (slope_compare m h a ha).1.trans (add_le_add hc le_rfl)

/-- Below the square root, a positive row increment strictly decreases
the integer quotient. -/
theorem quotientDrop_pos (m h a : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) (hm : a+h ≤ m) :
    1 ≤ quotientDrop m h a := by
  have hs : a ≤ m^2/(a+h) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < a+h), sq]
    exact Nat.mul_le_mul (by omega) hm
  have hu := hs.trans (Nat.le_mul_of_pos_right _ hh)
  unfold quotientDrop
  apply Nat.le_sub_of_add_le
  rw [Nat.le_div_iff_mul_le ha, Nat.add_mul, Nat.one_mul]
  have hv := Nat.div_mul_le_self (m^2) (a+h)
  rw [Nat.mul_add] at hv
  omega

end PrimeGeometry.Layers
