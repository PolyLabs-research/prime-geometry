import QuasiPolynomial

/-!
# A fixed winning curve on each residue class

Cross multiplication compares two polynomial quotients on a residue.
Taking the larger of finitely many cutoffs also makes ties permanent.
-/

namespace PrimeGeometry.Layers

/-- On the chosen class, f equals a natural polynomial divided by a
    positive constant. -/
def CurveOn (M r : Nat) (f : Nat → Nat) : Prop :=
  ∃ (d : Nat) (p : Nat → Nat), 0 < d ∧ NatPoly p ∧ ∀ x, x % M = r → p x = d * f x

/-- Compare twice each cross product, adding one on one side. This
    separates strict inequality from the reverse weak inequality. -/
private theorem CurveOn.compare {M r : Nat} {f g : Nat → Nat}
    (hf : CurveOn M r f) (hg : CurveOn M r g) :
    ∃ N : Nat, (∀ x, N ≤ x → x % M = r → f x < g x) ∨
      (∀ x, N ≤ x → x % M = r → g x ≤ f x) := by
  obtain ⟨a,p,ha,hp,ep⟩ := hf
  obtain ⟨b,q,hb,hq,eq⟩ := hg
  have fp := ((NatPoly.const 2).mul ((NatPoly.const b).mul hp)).add (.const 1)
  have gq := (NatPoly.const 2).mul ((NatPoly.const a).mul hq)
  obtain ⟨N,less | more⟩ := fp.compare gq
  · refine ⟨N,.inl ?_⟩
    intro x hx hr
    have h : 2 * (b * p x) + 1 ≤ 2 * (a * q x) := less x hx
    rw [ep x hr, eq x hr, Nat.mul_left_comm b a] at h
    exact Nat.lt_of_mul_lt_mul_left (a := b)
      (Nat.lt_of_mul_lt_mul_left (a := a) (by omega))
  · refine ⟨N,.inr ?_⟩
    intro x hx hr
    have h : 2 * (a * q x) ≤ 2 * (b * p x) + 1 := more x hx
    rw [ep x hr, eq x hr, Nat.mul_left_comm b a] at h
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left (by omega) ha) hb

private def Beats (M r N : Nat) (f g : Nat → Nat) : Prop :=
  (∀ x, N ≤ x → x % M = r → g x = f x) ∨
  (∀ x, N ≤ x → x % M = r → g x < f x)

private theorem Beats.refl (M r N : Nat) (f : Nat → Nat) :
    Beats M r N f f := .inl (fun _ _ _ => rfl)

private theorem Beats.later {M r N K : Nat} {f g : Nat → Nat}
    (h : Beats M r N f g) (le : N ≤ K) : Beats M r K f g :=
  h.imp (fun e x hx => e x (Nat.le_trans le hx)) (fun t x hx => t x (Nat.le_trans le hx))

private theorem Beats.trans {M r N : Nat} {f g h : Nat → Nat}
    (a : Beats M r N f g) (b : Beats M r N g h) : Beats M r N f h := by
  rcases a with a | a <;> rcases b with b | b
  · exact .inl (fun x hx hr => (b x hx hr).trans (a x hx hr))
  · exact .inr (fun x hx hr => by rw [← a x hx hr]; exact b x hx hr)
  · exact .inr (fun x hx hr => by rw [b x hx hr]; exact a x hx hr)
  · exact .inr (fun x hx hr => Nat.lt_trans (b x hx hr) (a x hx hr))

private theorem CurveOn.order {M r : Nat} {f g : Nat → Nat}
    (hf : CurveOn M r f) (hg : CurveOn M r g) :
    ∃ N : Nat, Beats M r N f g ∨ Beats M r N g f := by
  obtain ⟨N,lt | ge⟩ := hf.compare hg
  · exact ⟨N,.inr (.inr lt)⟩
  obtain ⟨K,gt | le⟩ := hg.compare hf
  · exact ⟨K,.inl (.inr gt)⟩
  exact ⟨N+K,.inl (.inl (fun x hx hr => Nat.le_antisymm
    (ge x (by omega) hr) (le x (by omega) hr)))⟩

private theorem one_residue {α : Type} (M r : Nat) (s : List α) (h : s ≠ [])
    (f : α → Nat → Nat) (poly : ∀ a ∈ s, CurveOn M r (f a)) :
    ∃ N : Nat, ∃ a ∈ s, ∀ y ∈ s, Beats M r N (f a) (f y) := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    by_cases empty : s = []
    · subst s
      refine ⟨0,a,.head _,?_⟩
      intro y hy
      have := List.mem_singleton.mp hy
      subst y
      exact Beats.refl _ _ _ _
    obtain ⟨N,b,hb,win⟩ := ih empty (fun y hy => poly y (.tail _ hy))
    obtain ⟨K,wa | wb⟩ := (poly a (.head _)).order (poly b (.tail _ hb))
    · refine ⟨N+K,a,.head _,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Beats.refl _ _ _ _
      · exact (wa.later (K := N+K) (by omega)).trans ((win y hy).later (by omega))
    · refine ⟨N+K,b,.tail _ hb,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact wb.later (by omega)
      · exact (win y hy).later (by omega)

/-- After one common cutoff, each candidate either always ties the
    winner or always loses to it on the given residue class. -/
theorem choose_curve_with_ties {α : Type} (M : Nat) (s : List α) (h : s ≠ [])
    (f : α → Nat → Nat) (poly : ∀ a ∈ s, ∀ r, r < M → CurveOn M r (f a)) :
    ∃ N : Nat, ∀ r, r < M → ∃ a ∈ s, ∀ y ∈ s,
      (∀ x, N ≤ x → x % M = r → f y x = f a x) ∨
      (∀ x, N ≤ x → x % M = r → f y x < f a x) := by
  suffices ∀ k, k ≤ M → ∃ N : Nat, ∀ r, r < k → ∃ a ∈ s, ∀ y ∈ s,
      Beats M r N (f a) (f y) from this M (Nat.le_refl _)
  intro k
  induction k with
  | zero => exact fun _ => ⟨0,fun _ hr => False.elim (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨N,old⟩ := ih (by omega)
    obtain ⟨K,a,ha,win⟩ := one_residue M k s h f (fun y hy => poly y hy k hk)
    refine ⟨N+K,?_⟩
    intro r hr
    by_cases eq : r = k
    · subst r
      exact ⟨a,ha,fun y hy => (win y hy).later (by omega)⟩
    obtain ⟨b,hb,best⟩ := old r (by omega)
    exact ⟨b,hb,fun y hy => (best y hy).later (by omega)⟩

/-- A single candidate realizes the maximum at all sufficiently large
    arguments of a given residue. The cutoff is uniform over residues. -/
theorem choose_curve {α : Type} (M : Nat) (s : List α) (h : s ≠ [])
    (f : α → Nat → Nat) (poly : ∀ a ∈ s, ∀ r, r < M → CurveOn M r (f a)) :
    ∃ N : Nat, ∀ r, r < M → ∃ a ∈ s, ∀ x, N ≤ x → x % M = r → ∀ y ∈ s, f y x ≤ f a x := by
  obtain ⟨N,all⟩ := choose_curve_with_ties M s h f poly
  refine ⟨N,?_⟩
  intro r hr
  obtain ⟨a,ha,win⟩ := all r hr
  refine ⟨a,ha,?_⟩
  intro x hx eq y hy
  rcases win y hy with same | lt
  · exact Nat.le_of_eq (same x hx eq)
  · exact Nat.le_of_lt (lt x hx eq)

end PrimeGeometry.Layers
