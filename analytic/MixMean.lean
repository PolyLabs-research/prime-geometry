module

public import MixBalance

/-!
# Averaging pairs of translates

For each listed step u, average the values at t and t+u. A step of
length u flips the parity of ⌊t/u⌋. Other steps preserve this symmetry,
so as soon as u occurs in the list, its parity has mean one half.
-/

@[expose] public section

namespace PrimeGeometry.Layers

open Finset

/-- Apply one two-point average for each step in the list. -/
noncomputable def pairMean (s : List ℕ) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  match s with
  | [] => f t
  | u :: us => (pairMean us f t + pairMean us f (t+u))/2

theorem pairMean_add (s : List ℕ) (f g : ℕ → ℝ) (t : ℕ) :
    pairMean s (fun x => f x + g x) t = pairMean s f t + pairMean s g t := by
  induction s generalizing t with
  | nil => rfl
  | cons u us ih =>
    simp only [pairMean, ih]
    ring

theorem pairMean_const_mul (s : List ℕ) (c : ℝ) (f : ℕ → ℝ) (t : ℕ) :
    pairMean s (fun x => c * f x) t = c * pairMean s f t := by
  induction s generalizing t with
  | nil => rfl
  | cons u us ih =>
    simp only [pairMean, ih]
    ring

theorem pairMean_mul_const (s : List ℕ) (f : ℕ → ℝ) (c : ℝ) (t : ℕ) :
    pairMean s (fun x => f x * c) t = pairMean s f t * c := by
  simpa only [mul_comm c] using pairMean_const_mul s c f t

theorem pairMean_neg (s : List ℕ) (f : ℕ → ℝ) (t : ℕ) :
    pairMean s (fun x => -f x) t = -pairMean s f t := by
  simpa only [neg_one_mul] using pairMean_const_mul s (-1) f t

theorem pairMean_sub (s : List ℕ) (f g : ℕ → ℝ) (t : ℕ) :
    pairMean s (fun x => f x - g x) t = pairMean s f t - pairMean s g t := by
  simp only [sub_eq_add_neg, pairMean_add, pairMean_neg]

theorem pairMean_sum (s : List ℕ) {ι : Type} (S : Finset ι) (f : ι → ℕ → ℝ) (t : ℕ) :
    pairMean s (fun x => ∑ i ∈ S, f i x) t = ∑ i ∈ S, pairMean s (f i) t := by
  induction s generalizing t with
  | nil => rfl
  | cons u us ih =>
    simp only [pairMean, ih, ← sum_add_distrib, sum_div]

private theorem pairMean_flip (s : List ℕ) (f : ℕ → ℝ) (u t : ℕ)
    (h : ∀ x, f x + f (x+u) = 1) :
    pairMean s f t + pairMean s f (t+u) = 1 := by
  induction s generalizing t with
  | nil => exact h t
  | cons v vs ih =>
    simp only [pairMean]
    rw [Nat.add_right_comm t u v]
    linarith only [ih t, ih (t+v)]

/-- One occurrence of the block length suffices to balance its parity. -/
theorem pairMean_parity (s : List ℕ) (u t : ℕ) (hu : 1 ≤ u) (hsu : u ∈ s) :
    pairMean s (fun x => (↑(x/u % 2) : ℝ)) t = 1/2 := by
  induction s generalizing t with
  | nil => simp at hsu
  | cons v vs ih =>
    rcases List.mem_cons.mp hsu with rfl | h
    · rw [pairMean, pairMean_flip]
      intro x
      rw [Nat.add_div_right _ hu]
      exact_mod_cast (show x/u % 2 + (x/u+1) % 2 = 1 by omega)
    · rw [pairMean, ih t h, ih (t+v) h]
      ring

/-- Both endpoint parities have mean one half, so the difference vanishes. -/
theorem pairMean_parityGap (s : List ℕ) (u v t : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hsu : u ∈ s) (hsv : v ∈ s) :
    pairMean s (parityGap u v) t = 0 := by
  unfold parityGap
  rw [pairMean_sub, pairMean_parity s u t hu hsu, pairMean_parity s v t hv hsv, sub_self]

end PrimeGeometry.Layers
