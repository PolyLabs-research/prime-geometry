import Std

/-!
# Eventual comparison of natural polynomials

The variable will measure width beyond a fixed offset. This permits
natural coefficients throughout. In Horner form, a strict difference
of the two tails outweighs both constant terms at large inputs.
-/

namespace PrimeGeometry.Layers

/-- Natural-valued functions built by addition and multiplication. -/
inductive NatPoly : (Nat → Nat) → Prop
  | const (a : Nat) : NatPoly (fun _ => a)
  | var : NatPoly (fun x => x)
  | add {f g : Nat → Nat} : NatPoly f → NatPoly g → NatPoly (fun x => f x + g x)
  | mul {f g : Nat → Nat} : NatPoly f → NatPoly g → NatPoly (fun x => f x * g x)

private inductive Horner : (Nat → Nat) → Prop
  | zero : Horner (fun _ => 0)
  | step (a : Nat) {f : Nat → Nat} : Horner f → Horner (fun x => a + x * f x)

private theorem Horner.const (a : Nat) : Horner (fun _ => a) := by
  simpa using Horner.step a Horner.zero

private theorem Horner.add {f g : Nat → Nat} (hf : Horner f) (hg : Horner g) :
    Horner (fun x => f x + g x) := by
  induction hf generalizing g with
  | zero => simpa using hg
  | @step a f hf ih =>
    cases hg with
    | zero => simpa using Horner.step a hf
    | @step b g hg =>
      have eq : (fun x => a + x * f x + (b + x * g x)) =
          (fun x => (a + b) + x * (f x + g x)) := by
        funext x
        rw [Nat.mul_add]
        omega
      rw [eq]
      exact Horner.step (a+b) (ih hg)

private theorem Horner.scale (k : Nat) {f : Nat → Nat} (hf : Horner f) :
    Horner (fun x => k * f x) := by
  induction hf with
  | zero => simpa using Horner.zero
  | @step a f hf ih =>
    simpa only [Nat.mul_add, Nat.mul_left_comm k] using Horner.step (k*a) ih

private theorem Horner.mul {f g : Nat → Nat} (hf : Horner f) (hg : Horner g) :
    Horner (fun x => f x * g x) := by
  induction hf with
  | zero => simpa using Horner.zero
  | @step a f hf ih =>
    simpa only [Nat.add_mul, Nat.mul_assoc, Nat.zero_add] using
      Horner.add (Horner.scale a hg) (Horner.step 0 ih)

private theorem NatPoly.horner {f : Nat → Nat} (hf : NatPoly f) : Horner f := by
  induction hf with
  | const a => exact Horner.const a
  | var => simpa using Horner.step 0 (Horner.const 1)
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

private theorem Horner.sign {f : Nat → Nat} (hf : Horner f) :
    (∀ n, 1 ≤ n → f n = 0) ∨ (∀ n, 1 ≤ n → 0 < f n) := by
  induction hf with
  | zero => exact .inl (fun _ _ => rfl)
  | @step a f _ ih =>
    rcases ih with hz | hp
    · by_cases ha : a = 0
      · exact .inl (fun n hn => by simp [ha, hz n hn])
      · exact .inr (fun n hn => by dsimp only; omega)
    · exact .inr (fun n hn => Nat.add_pos_right a (Nat.mul_pos hn (hp n hn)))

private theorem tail_strict {a b n x y : Nat} (ha : a < n) (h : x < y) :
    a + n * x < b + n * y := by
  have step := Nat.mul_le_mul_left n (show x+1 ≤ y from h)
  rw [Nat.mul_add, Nat.mul_one] at step
  omega

private theorem Horner.order {f g : Nat → Nat} (hf : Horner f) (hg : Horner g) :
    ∃ N : Nat, (∀ n, N ≤ n → f n < g n) ∨ (∀ n, N ≤ n → f n = g n) ∨
      (∀ n, N ≤ n → g n < f n) := by
  induction hf generalizing g with
  | zero =>
    rcases hg.sign with hz | hp
    · exact ⟨1,.inr (.inl (fun n hn => (hz n hn).symm))⟩
    · exact ⟨1,.inl hp⟩
  | @step a f hf ih =>
    cases hg with
    | zero =>
      rcases (Horner.step a hf).sign with hz | hp
      · exact ⟨1,.inr (.inl hz)⟩
      · exact ⟨1,.inr (.inr hp)⟩
    | @step b g hg =>
      obtain ⟨N,hlt | heq | hgt⟩ := ih hg
      · exact ⟨N+a+1,.inl (fun n hn => tail_strict (by omega) (hlt n (by omega)))⟩
      · rcases Nat.lt_trichotomy a b with lt | eq | gt
        · exact ⟨N,.inl (fun n hn => by dsimp only; rw [heq n hn]; omega)⟩
        · exact ⟨N,.inr (.inl (fun n hn => by dsimp only; rw [heq n hn, eq]))⟩
        · exact ⟨N,.inr (.inr (fun n hn => by dsimp only; rw [heq n hn]; omega))⟩
      · exact ⟨N+b+1,.inr (.inr (fun n hn => tail_strict (by omega) (hgt n (by omega))))⟩

/-- Two polynomials have a fixed weak order beyond some threshold. -/
theorem NatPoly.compare {f g : Nat → Nat} (hf : NatPoly f) (hg : NatPoly g) :
    ∃ N : Nat, (∀ n, N ≤ n → f n ≤ g n) ∨ (∀ n, N ≤ n → g n ≤ f n) := by
  obtain ⟨N,h | h | h⟩ := hf.horner.order hg.horner
  · exact ⟨N,.inl (fun n hn => Nat.le_of_lt (h n hn))⟩
  · exact ⟨N,.inl (fun n hn => Nat.le_of_eq (h n hn))⟩
  · exact ⟨N,.inr (fun n hn => Nat.le_of_lt (h n hn))⟩

end PrimeGeometry.Layers
