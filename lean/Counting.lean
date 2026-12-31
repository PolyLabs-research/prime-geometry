import Families
import Lift
import Spacing

/-!
# How many cycles does each layer produce?

The shorter phases and the indexed gap patterns form a finite product.
Every simultaneous orbit in this product has size lcm(L,d). The crucial
point is that two such orbits cannot collide after expansion (same_cycle).
We can therefore count them before expanding, then use the actual visit
rule to enumerate the phases of the resulting cycles.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Stride PrimeGeometry.OrbitCount PrimeGeometry.Patterns

theorem Profile.shift {n b H : Nat} {s : Stats} {q : Q}
    (pr : Profile n b H s q) (hn : 0 < n) (hs : 0 < s.period) (i : Nat) :
    Profile n b H s (run step i q) := by
  have closed := (pr.period _).mpr (Nat.dvd_refl _)
  obtain ⟨l,f,h⟩ := run_props q (by rw [pr.width]; exact hn) i
  refine ⟨l.trans pr.width, f.trans pr.funds, h.trans pr.level, ?_,
    fun k => (shift_iff step hs closed i k).trans (pr.period k),
    (total_shift step edge closed i).trans pr.edges⟩
  obtain ⟨j,hj⟩ := go_back step hs closed i
  obtain ⟨k,hk⟩ := pr.block
  exact ⟨j+k,by rw [run_add,hj]; exact hk⟩

private theorem base (n : Nat) (hn : 0 < n) :
    Counted n 0 0 ⟨1,0,1⟩ (Family n []) := by
  let z : Q := (List.replicate n false,0)
  have hz : Block z := by
    obtain _|n := n
    · contradiction
    · simp [Block,front,z,List.replicate_succ]
  have stepz : step z = z := by
    obtain _|n := n
    · contradiction
    · unfold z
      rw [List.replicate_succ, step_cons, Probe.visit, ← List.replicate_succ',
        List.replicate_succ]
  have lev (k : Nat) : peaks false (List.replicate k false) = 0 := by
    induction k <;> simp [List.replicate_succ, peaks, peak, *]
  refine ⟨hn, Nat.zero_lt_one, ?_, ?_, [z], by simp, rfl, by simp [Family,z]⟩
  · rintro q hq
    rw [Family] at hq ⊢
    subst q; exact stepz
  · intro q hq
    change q = z at hq
    subst q
    refine ⟨by simp [z], by simp [budget,z,List.count_replicate], ?_, ⟨0,hz⟩, ?_, ?_⟩
    · rw [height, emit, hz.1, hz.2, Probe.visit]
      exact lev n
    · intro k
      exact iff_of_true (by simpa using repeats step z 1 stepz k) (Nat.one_dvd k)
    · change edge z + 0 = 0
      simp [edge,hz.1,peak]

variable {n h b A H d : Nat} {s : Stats} {F : Q → Prop}

/-- The new width n satisfies n+1 = h+2H. The height A from the
    previous layer accounts for all mandatory insertions. -/
private theorem restored_profile (short : Counted h b A s F)
    (width : n+1 = h+2*H) (high : 0 < H) (order : A ≤ H) (hd : 0 < d)
    (p : Phase) (fq : F p.1) (pm : p.2 ∈ exactPatterns h (H-A) d) :
    Fits p ∧ Profile n (H+b) H (restore h (H-A) d s) (expand p) := by
  have pr := short.profile _ fq
  obtain ⟨len,sum,per⟩ := (mem_exactPatterns _ _ _ _ hd).mp pm
  have heightEq : p.2.sum + height p.1 = H := by rw [sum,pr.level]; omega
  have fit : Fits p := ⟨pr.width ▸ short.width, pr.width.trans len.symm, heightEq ▸ high⟩
  let P := Nat.lcm s.period d
  have both := phase_period p s.period d pr.period per
  have joint : 0 < P := Nat.lcm_pos short.pos hd
  have count := insert_total p s.period P (len ▸ short.width) short.pos
    (Nat.dvd_lcm_left _ _) ((pr.period _).mpr (Nat.dvd_refl _))
    ((per _).mpr (Nat.dvd_lcm_right _ _))
  rw [pr.edges,sum,len] at count
  have time : (restore h (H-A) d s).period = clock p P := by
    rw [clock,count]; rfl
  obtain ⟨l,f⟩ := expanded_size p fit.pos fit.len
  rw [heightEq,pr.width] at l
  rw [heightEq,pr.funds] at f
  refine ⟨fit, by omega, by omega, (lift_height p fit pr.block).trans heightEq, ?_, ?_, ?_⟩
  · obtain ⟨i,bi⟩ := pr.block
    refine ⟨clock p i,?_⟩
    rw [(traverse p fit i).1,expanded_block _ (fits_run fit i),phase_run]
    exact bi
  · rw [time]
    exact lift_period p fit pr.block P joint both
  · rw [time,(traverse p fit P).2,count]
    rfl

/-- The one-layer counting theorem. The number of new cycles per old
    one is L * indexedCount h (H-A) d / lcm(L,d). The equalities in
    Counted describe actual states of the visit map. -/
theorem restore_count (short : Counted h b A s F)
    (width : n+1 = h+2*H) (high : 0 < H) (order : A ≤ H) (div : d ∣ h) :
    Counted n (H+b) H (restore h (H-A) d s) (fun q =>
      ∃ p : Phase, F p.1 ∧ p.2 ∈ exactPatterns h (H-A) d ∧
        ∃ t, run step t (expand p) = q) := by
  let ms := exactPatterns h (H-A) d
  let P := Nat.lcm s.period d
  let S := restore h (H-A) d s
  have hn : 0 < n := by omega
  have hd := Nat.pos_of_dvd_of_pos div short.width
  have joint : 0 < P := Nat.lcm_pos short.pos hd
  have pos : 0 < S.period := Nat.add_pos_left joint _
  have profile := restored_profile short width high order hd
  refine ⟨hn,pos,?_,?_,?_⟩
  · rintro _ ⟨p,f,m,t,rfl⟩
    exact ⟨p,f,m,t+1, by rw [run_add]; rfl⟩
  · rintro _ ⟨p,f,m,t,rfl⟩
    exact (profile p f m).2.shift hn pos t
  obtain ⟨xs, nx, size, members⟩ := short.phases
  let ps := pairs xs ms
  have member (p : Phase) : p ∈ ps ↔ F p.1 ∧ p.2 ∈ ms := by
    rw [show ps = pairs xs ms from rfl,mem_pairs,members]
  have distinct : ps.Nodup := pairs_nodup _ _ nx (exactPatterns_nodup _ _ _)
  have closed (p : Phase) (hp : p ∈ ps) : advance p ∈ ps := by
    obtain ⟨fq,pm⟩ := (member _).mp hp
    exact (member _).mpr ⟨short.closed _ fq,rotate_exact hd pm⟩
  have periods (p : Phase) (hp : p ∈ ps) : ∀ k, run advance k p = p ↔ P ∣ k := by
    obtain ⟨fq,pm⟩ := (member _).mp hp
    exact phase_period p _ _ (short.profile _ fq).period
      ((mem_exactPatterns _ _ _ _ hd).mp pm).2.2
  obtain ⟨rs, nr, length, _, sub, cover, unique⟩ :=
    orbit_count advance ps P distinct closed joint periods
  have mult : rs.length = S.cycles := by
    rw [length, length_pairs, size]
    unfold ms
    rw [← indexedCount_eq _ _ _ short.width div, Nat.mul_assoc,
      Nat.mul_div_assoc _ (copies_dvd _ _ _ _ short.width hd)]
    rfl
  have good (p : Phase) (hp : p ∈ rs) : Fits p ∧ Profile n (H+b) H S (expand p) :=
    let u := (member p).mp (sub p hp)
    profile p u.1 u.2
  have separate (p : Phase) (hp : p ∈ rs) (r : Phase) (hr : r ∈ rs)
      (t : Nat) (ht : run step t (expand p) = expand r) : p = r := by
    have br := (short.profile _ ((member _).mp (sub r hr)).1).block
    have cr := (periods r (sub r hr) P).mpr (Nat.dvd_refl _)
    obtain ⟨k,hk⟩ := (same_cycle (good _ hp).1 (good _ hr).1 br joint cr).mp ⟨t,ht⟩
    exact unique p hp r hr k hk
  have nd : (rs.map expand).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ nr
    intro p r hp hr ne eq
    exact ne (separate p hp r hr 0 eq)
  have per : ∀ q ∈ rs.map expand, ∀ k, run step k q = q ↔ S.period ∣ k := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact (good p hp).2.period
  have uniq : ∀ q ∈ rs.map expand, ∀ r ∈ rs.map expand, ∀ t, run step t q = r → q = r := by
    intro x hx y hy t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    exact congrArg expand (separate p hp r hr t ht)
  obtain ⟨ys, ny, len, mem⟩ := catalog step _ _ pos nd per uniq
  rw [List.length_map, mult] at len
  refine ⟨ys,ny,len,?_⟩
  intro x
  rw [mem]
  constructor
  · rintro ⟨y,hy,t,rfl⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    obtain ⟨fq,pm⟩ := (member _).mp (sub p hp)
    exact ⟨p,fq,pm,t,rfl⟩
  · rintro ⟨p,fq,pm,t,rfl⟩
    obtain ⟨r,hr,k,hk⟩ := cover p ((member _).mpr ⟨fq,pm⟩)
    exact ⟨expand r,List.mem_map.mpr ⟨r,hr,rfl⟩,clock r k + t,
      by rw [run_add,(traverse r (good r hr).1 k).1,hk]⟩

/-- The full recurrence, for arbitrarily many layers. -/
theorem family_count (n : Nat) (a : Label) (ha : Valid n a) :
    Counted n (columns a).sum (top a) (census n a) (Family n a) := by
  induction a generalizing n with
  | nil => exact base n ha
  | cons p a ih =>
    obtain ⟨H,d⟩ := p
    obtain ⟨pos,le,order,div,valid⟩ := ha
    rw [census]
    exact restore_count (ih _ valid) (by omega) pos order div

end PrimeGeometry.Layers
