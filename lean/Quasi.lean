import GrowthSearch
import GrowthPartitions
import QuasiCurves
import QuasiWinner

/-!
# The longest first return is eventually quasi-polynomial

Fix a budget b and write the number of pairs as 2*b+1+x. There is a
positive modulus and one threshold valid on every residue of x. Above
the threshold, on each residue, one partition always wins. Each other
partition either always ties it or always falls short. The maximum is
a polynomial in x divided by a fixed positive integer on that residue.
-/

namespace PrimeGeometry.Layers

private theorem mem_budget {b : Nat} {cs : List Nat} :
    cs ∈ partitions b b ↔ Partition cs ∧ cs.sum = b := by
  rw [mem_partitions]
  constructor
  · exact fun ⟨p,e,_⟩ => ⟨p,e⟩
  rintro ⟨p,e⟩
  refine ⟨p,e,?_⟩
  cases cs <;> simp at e ⊢ <;> omega

private theorem budget_nonempty (b : Nat) : partitions b b ≠ [] := by
  have h : ∃ cs, cs ∈ partitions b b := by
    cases b with
    | zero => exact ⟨[],mem_budget.mpr ⟨by simp [Partition], rfl⟩⟩
    | succ b => exact ⟨[b+1],mem_budget.mpr ⟨by simp [Partition], by simp⟩⟩
  obtain ⟨_,hm⟩ := h
  exact List.ne_nil_of_mem hm

/-- Above a single cutoff, each residue has a fixed maximizing column
    partition and a fixed set of all ties. -/
theorem stable_winners (b : Nat) :
    let u := 2*b+1
    ∃ N, ∀ r, r < growthMod b →
      ∃ cs, Partition cs ∧ cs.sum = b ∧
      (∀ x, N ≤ x → x % growthMod b = r →
        Longest (u+x) b (fullPeriod (u+x) cs)) ∧
      ∀ ys, Partition ys → ys.sum = b →
        (∀ x, N ≤ x → x % growthMod b = r →
          fullPeriod (u+x) ys = fullPeriod (u+x) cs) ∨
        (∀ x, N ≤ x → x % growthMod b = r →
          fullPeriod (u+x) ys < fullPeriod (u+x) cs) := by
  let u := 2*b+1
  let f := fun cs x => fullPeriod (u+x) cs
  have poly : ∀ cs ∈ partitions b b, ∀ r, r < growthMod b → CurveOn (growthMod b) r (f cs) := by
    intro cs h r hr
    obtain ⟨p,sum⟩ := mem_budget.mp h
    exact ⟨turnFactor (u+r) cs,fun x => (raw (u+x) cs).1,partition_curve b cs p sum r hr⟩
  obtain ⟨N,win⟩ := choose_curve_with_ties _ _ (budget_nonempty b) f poly
  refine ⟨N,?_⟩
  intro r hr
  obtain ⟨cs,hcs,best⟩ := win r hr
  obtain ⟨p,sum⟩ := mem_budget.mp hcs
  refine ⟨cs,p,sum,?_,fun _ q s => best _ (mem_budget.mpr ⟨q,s⟩)⟩
  intro x hx eq
  apply search_longest (u+x) b _ (by unfold u; omega) (by unfold u; omega)
  · intro ys q s
    rcases best ys (mem_budget.mpr ⟨q,s⟩) with tie | lt
    · exact Nat.le_of_eq (tie x hx eq)
    · exact Nat.le_of_lt (lt x hx eq)
  · exact ⟨cs,p,sum,rfl⟩

/-- Quasi-polynomiality for the original turn function. The variables
    are a modulus M, a cutoff N, a residue r, a denominator d and a
    natural-coefficient polynomial p in the shifted width x. -/
theorem longest_quasipolynomial (b : Nat) :
    ∃ M N : Nat, 0 < M ∧ ∀ r, r < M →
      ∃ (d : Nat) (p : Nat → Nat), 0 < d ∧ NatPoly p ∧
        ∀ x, N ≤ x → x % M = r → ∃ T, Longest (2*b+1+x) b T ∧ p x = d*T := by
  obtain ⟨N,win⟩ := stable_winners b
  refine ⟨growthMod b,N,growthMod_pos b,?_⟩
  intro r hr
  obtain ⟨cs,part,sum,best,_⟩ := win r hr
  obtain ⟨pos,poly,eq⟩ := partition_curve b cs part sum r hr
  refine ⟨_,_,pos,poly,?_⟩
  intro x hx he
  exact ⟨_,best x hx he,eq x he⟩

end PrimeGeometry.Layers
