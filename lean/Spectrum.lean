import Counting
import Coverage
import Unique
import Labels
import UnionCount
import PeriodWords
import Admissible

/-!
# Counting turn cycles, for every width and budget

The executable side uses labels, divisor sums, binomial coefficients and
the stride rule. Its specification uses the original turn map on all
legal words. In particular the specification does not mention deletion,
partitions, gaps or joint periods.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Stride PrimeGeometry.Patterns
open PrimeGeometry.Examples (Word starts turn mem_starts starts_nodup)

def turnPeriod (n : Nat) (s : Stats) := s.period / Nat.gcd n s.period
def turnCycles (n : Nat) (s : Stats) := s.cycles * Nat.gcd n s.period
def population (n : Nat) (a : Label) := (census n a).cycles * (census n a).period

def matching (n b T : Nat) :=
  (labels n b).filter fun a => turnPeriod n (census n a) == T

def blockedTotal (n b : Nat) := ((labels n b).map (population n)).sum

def remaining (n b : Nat) :=
  ((List.range (b+1)).map (binom n)).sum - blockedTotal n b

/-- The multiplicity at a requested least turn period. -/
def spectrum (n b T : Nat) :=
  ((matching n b T).map fun a => turnCycles n (census n a)).sum +
  if T = 2 then remaining n b / 2 else 0

theorem label_profile {n b : Nat} {a : Label} (ha : a ∈ labels n b) :
    Counted n b (top a) (census n a) (Family n a) := by
  obtain ⟨valid, sum⟩ := (mem_labels _ _ _).mp ha
  exact sum ▸ family_count _ _ valid

/-- Each positive entry in the recurrence counts distinct visit cycles
    with the prescribed label. A zero entry certifies an empty family. -/
theorem visit_multiplicity (n : Nat) (a : Label) (valid : Valid n a) :
    ∃ reps : List Q, reps.Nodup ∧ reps.length = (census n a).cycles ∧
      (∀ r ∈ reps, Family n a r ∧
        (∀ k, run step k r = r ↔ (census n a).period ∣ k) ∧
        total step edge (census n a).period r = (census n a).descents) ∧
      (∀ q, Family n a q → ∃ r ∈ reps, ∃ k, run step k r = q) ∧
      (∀ r ∈ reps, ∀ s ∈ reps, ∀ k, run step k r = s → r = s) := by
  have c := family_count _ _ valid
  obtain ⟨xs,nd,size,mem⟩ := c.phases
  obtain ⟨rs,nr,len,_,sub,cover,unique⟩ := OrbitCount.orbit_count step xs _ nd
    (fun q h => (mem _).mpr (c.closed q ((mem _).mp h))) c.pos
    (fun q h => (c.profile q ((mem _).mp h)).period)
  rw [size,Nat.mul_div_cancel _ c.pos] at len
  refine ⟨rs,nr,len,?_,fun q h => cover _ ((mem q).mpr h),unique⟩
  intro r hr
  have f := (mem r).mp (sub r hr)
  exact ⟨f,(c.profile _ f).period,(c.profile _ f).edges⟩

/-- Precisely the retained partitions occur on blocked walks. -/
theorem realized_partition (n b : Nat) {rows : List Nat} (p : Partition rows)
    (hb : rows.sum = b) :
    (∃ a ∈ labels n b, columns a = conjugate rows ∧ ∃ q, Family n a q) ↔
      2*b < n + rows.headD 0 := by
  rw [← admissible_rows n b p hb]
  constructor
  · rintro ⟨a, ha, eq, q, fq⟩
    have valid := ((mem_labels _ _ _).mp ha).1
    obtain ⟨rs,_,len,_,cover,_⟩ := visit_multiplicity n a valid
    obtain ⟨r, hr, _⟩ := cover _ fq
    exact ⟨a,valid,eq,len ▸ List.length_pos_of_mem hr⟩
  · rintro ⟨a,valid,eq,pos⟩
    obtain ⟨rs,_,len,mem,_⟩ := visit_multiplicity n a valid
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil rs
      (List.length_pos_iff.mp (show 0 < rs.length by omega))
    exact ⟨a,(mem_labels _ _ _).mpr ⟨valid,by rw [eq,conjugate_sum p,hb]⟩,eq,r,(mem r hr).1⟩

/-- Disjointness of the numerical indices holds on actual visit states. -/
theorem unique_family {n b : Nat} {a c : Label} {q : Q} (ha : a ∈ labels n b)
    (hc : c ∈ labels n b) (fa : Family n a q) (fc : Family n c q) : a = c :=
  label_unique family_count ((mem_labels _ _ _).mp ha).1 ((mem_labels _ _ _).mp hc).1 fa fc

theorem family_word {n b : Nat} {a : Label} {w : Word} (ha : a ∈ labels n b)
    (fw : Family n a (initQueue b w)) :
    w ∈ blockedStarts n b ∧ Exact b (turnPeriod n (census n a)) w := by
  have c := label_profile ha
  have p := c.profile _ fw
  refine ⟨(mem_blockedStarts _ _ _ c.width).mpr ⟨(mem_starts _ _ _).mpr
    ⟨p.width,?_⟩, p.block⟩, profile_exact c.width c.pos p⟩
  have f := p.funds
  simp only [budget, initQueue] at f
  omega

/-- Within a family, projection to words is injective since the
    budget and the word determine the remaining supply. -/
private theorem family_words {n b : Nat} {a : Label} (ha : a ∈ labels n b) :
    ∃ ws : List Word, ws.Nodup ∧ ws.length = population n a ∧
      ∀ w, w ∈ ws ↔ Family n a (initQueue b w) := by
  have c := label_profile ha
  obtain ⟨qs,nd,len,mem⟩ := c.phases
  have recover (q : Q) (hq : q ∈ qs) : initQueue b q.1 = q := by
    have f := (c.profile _ ((mem q).mp hq)).funds
    unfold budget at f
    exact Prod.ext rfl (show b - q.1.count true = q.2 by omega)
  refine ⟨qs.map Prod.fst, ?_, by rw [List.length_map]; exact len, ?_⟩
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ nd
    intro p q hp hq ne eq
    exact ne ((recover p hp).symm.trans ((congrArg (initQueue b) eq).trans (recover q hq)))
  · intro w
    rw [List.mem_map]
    constructor
    · rintro ⟨q,hq,rfl⟩
      rw [recover q hq]
      exact (mem q).mp hq
    · exact fun fw => ⟨_,(mem _).mpr fw,rfl⟩

private theorem sum_families {n b : Nat} (as : List Label) (ws : List Word)
    (na : as.Nodup) (nw : ws.Nodup) (sub : as ⊆ labels n b)
    (cover : ∀ w, w ∈ ws ↔ ∃ a ∈ as, Family n a (initQueue b w)) :
    ws.length = (as.map (population n)).sum := by
  exact union_count ws as (fun a w => Family n a (initQueue b w)) (population n) nw na
    (fun _ ha => family_words (sub ha)) cover
    (fun _ _ ha _ hc => unique_family (sub ha) (sub hc))

theorem blocked_total (n b : Nat) (hn : 0 < n) :
    (blockedStarts n b).length = blockedTotal n b := by
  refine sum_families (labels n b) _ (labels_nodup n b)
    (List.Pairwise.filter _ (starts_nodup _ _)) (fun _ h => h) ?_
  intro w
  constructor
  · intro hw
    obtain ⟨a,valid,sum,fw⟩ := blocked_label n b hn w hw
    exact ⟨a,(mem_labels _ _ _).mpr ⟨valid,sum⟩,fw⟩
  · exact fun ⟨_,ha,fw⟩ => (family_word ha fw).1

theorem remaining_eq (n b : Nat) (hn : 0 < n) :
    remaining n b = (unblockedStarts n b).length ∧ 2 ∣ remaining n b := by
  have size : (blockedStarts n b).length + (unblockedStarts n b).length = (starts n b).length :=
    by simpa [blockedStarts, unblockedStarts] using
      (List.filter_append_perm (hasBlock b) (starts n b)).length_eq
  obtain ⟨rs,_,_,twice,_⟩ := unblocked_turn_count n b hn
  rw [remaining, ← starts_length, ← blocked_total n b hn]
  exact ⟨by omega, rs.length, by omega⟩

private theorem matched_size (n b T : Nat) (hn : 0 < n) :
    ((returning n b T).filter (hasBlock b)).length =
    ((matching n b T).map (fun a => turnCycles n (census n a))).sum * T := by
  have sub : matching n b T ⊆ labels n b := fun _ hx => (List.mem_filter.mp hx).1
  have cover (w : Word) : w ∈ (returning n b T).filter (hasBlock b) ↔
      ∃ a ∈ matching n b T, Family n a (initQueue b w) := by
    rw [List.mem_filter, mem_returning]
    constructor
    · rintro ⟨⟨legal,per⟩,blk⟩
      obtain ⟨a, valid, sum, fw⟩ := blocked_label n b hn w (List.mem_filter.mpr ⟨legal,blk⟩)
      have ha := (mem_labels n b a).mpr ⟨valid, sum⟩
      have same := exact_unique (family_word ha fw).2 per
      exact ⟨a, List.mem_filter.mpr ⟨ha, beq_iff_eq.mpr same⟩, fw⟩
    · rintro ⟨a,ha,fw⟩
      have f := family_word (sub ha) fw
      obtain ⟨legal,blk⟩ := List.mem_filter.mp f.1
      have eq : turnPeriod n (census n a) = T := beq_iff_eq.mp (List.mem_filter.mp ha).2
      exact ⟨⟨legal,eq ▸ f.2⟩,blk⟩
  rw [sum_families _ _ (List.Pairwise.filter _ (labels_nodup n b))
    (List.Pairwise.filter _ (returning_nodup n b T)) sub cover]
  have aux (ls : List Label) (hs : ls ⊆ matching n b T) :
      (ls.map (population n)).sum = (ls.map fun a => turnCycles n (census n a)).sum * T := by
    induction ls with
    | nil => simp
    | cons a ls ih =>
      have ha := hs (.head _)
      have eq : turnPeriod n (census n a) = T := beq_iff_eq.mp (List.mem_filter.mp ha).2
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.add_mul,
        ih (fun _ h => hs (.tail _ h))]
      apply congrArg (· + _)
      unfold population turnCycles
      rw [← eq, turnPeriod, Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact aux _ (fun _ h => h)

private theorem complementary_size (n b T : Nat) (hn : 0 < n) :
    ((returning n b T).filter (fun w => !hasBlock b w)).length =
      (if T = 2 then remaining n b / 2 else 0) * T := by
  have hu (w : Word) (hw : w ∈ unblockedStarts n b) : Exact b 2 w := by
    obtain ⟨legal,un⟩ := (mem_unblockedStarts n b w hn).mp hw
    obtain ⟨len,bound⟩ := (mem_starts n b w).mp legal
    have per := un.period (show 0 < w.length by omega)
    rw [init_budget _ _ bound] at per
    exact ⟨by decide,per⟩
  have mem (w : Word) : w ∈ (returning n b T).filter (fun w => !hasBlock b w) ↔
      w ∈ unblockedStarts n b ∧ T = 2 := by
    rw [List.mem_filter,mem_returning]
    constructor
    · rintro ⟨⟨legal,per⟩,neg⟩
      have h : w ∈ unblockedStarts n b := List.mem_filter.mpr ⟨legal,neg⟩
      exact ⟨h, exact_unique per (hu w h)⟩
    · rintro ⟨h,rfl⟩
      exact ⟨⟨(List.mem_filter.mp h).1,hu w h⟩,(List.mem_filter.mp h).2⟩
  split
  next h =>
    have perm := (List.perm_ext_iff_of_nodup
      (List.Pairwise.filter (fun w => !hasBlock b w) (returning_nodup n b T))
      (show (unblockedStarts n b).Nodup from List.Pairwise.filter _ (starts_nodup n b))).mpr
      (fun w => by simpa only [h,and_true] using mem w)
    rw [perm.length_eq,h,Nat.div_mul_cancel (remaining_eq n b hn).2,(remaining_eq n b hn).1]
  next h =>
    rw [List.eq_nil_iff_forall_not_mem.mpr (fun w hw => h ((mem w).mp hw).2)]
    simp

/-- Count legal words of a given least turn period, including the
    complementary two-cycles. No divisibility assumption on n is needed. -/
theorem spectrum_size (n b T : Nat) (hn : 0 < n) :
    (returning n b T).length = spectrum n b T * T := by
  have size := (List.filter_append_perm (hasBlock b) (returning n b T)).length_eq
  rw [List.length_append, matched_size _ _ _ hn, complementary_size _ _ _ hn] at size
  rw [spectrum, Nat.add_mul]
  exact size.symm

/-- General counting theorem. There is one listed representative per
    cycle of least period T, and the number of representatives is exactly
    the value of the numerical formula. The last two clauses give
    coverage and uniqueness under the original turn rule. -/
theorem general_counting (n b T : Nat) (hn : 0 < n) (ht : 0 < T) :
    ∃ reps : List Word, reps.Nodup ∧ reps.length = spectrum n b T ∧
      (∀ r ∈ reps, r ∈ starts n b ∧ Exact b T r) ∧
      (∀ w ∈ starts n b, Exact b T w → ∃ r ∈ reps, ∃ k, run (turn b) k r = w) ∧
      (∀ r ∈ reps, ∀ s ∈ reps, ∀ k, run (turn b) k r = s → r = s) := by
  obtain ⟨rs,nd,len,_,mem,cov,sep⟩ := returning_reps n b T ht
  rw [spectrum_size _ _ _ hn,Nat.mul_div_cancel _ ht] at len
  exact ⟨rs,nd,len,fun r hr => (mem_returning _ _ _ _).mp (mem r hr),
    fun w hw per => cov w ((mem_returning _ _ _ _).mpr ⟨hw,per⟩),sep⟩

end PrimeGeometry.Layers
