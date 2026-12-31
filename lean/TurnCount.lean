import OrbitCount
import QueueWalk

/-!
# Existence of visit periods and counting turns

Every visit is reversible. Since width and budget stay fixed, even a
very long trajectory must return to its starting state. Sampling once
per queue length splits each visit cycle into a precise number of turn
cycles. The representatives below refer to the original turn function.
-/

namespace PrimeGeometry.Layers

open PrimeGeometry.Probe PrimeGeometry.Stride PrimeGeometry.OrbitCount
open PrimeGeometry.Examples

/-- The last bit and new supply recover the old front and supply. -/
theorem step_injective {q r : Q} (hq : 0 < q.1.length) (hr : 0 < r.1.length)
    (eq : step q = step r) : q = r := by
  obtain ⟨_|⟨x,xs⟩,f⟩ := q
  · simp at hq
  obtain ⟨_|⟨y,ys⟩,g⟩ := r
  · simp at hr
  rw [step_cons, step_cons, Prod.mk.injEq] at eq
  have same := List.append_inj_left' eq.1 rfl
  have bits := List.append_inj_right' eq.1 rfl
  have supply := eq.2
  subst ys
  cases x <;> cases y <;> cases f <;> cases g <;>
    simp [visit] at bits supply ⊢ <;> assumption

private theorem cancel_steps {q r : Q} (hq : 0 < q.1.length) (hr : 0 < r.1.length)
    (k : Nat) (eq : run step k q = run step k r) : q = r := by
  induction k generalizing q r with
  | zero => exact eq
  | succ k ih =>
    exact step_injective hq hr (ih (by rwa [step_length hq]) (by rwa [step_length hr]) eq)

private theorem first_return {α : Type} (f : α → α) (x : α)
    (k : Nat) (pos : 0 < k) (closed : run f k x = x) :
    ∃ L, 0 < L ∧ ∀ t, run f t x = x ↔ L ∣ t := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃ i, 0 < i ∧ i < k ∧ run f i x = x
    · obtain ⟨i, hi, lt, ret⟩ := earlier
      exact ih i lt hi ret
    · exact ⟨k, pos, return_iff f x k pos closed
        (fun i hi lt ret => earlier ⟨i, hi, lt, ret⟩)⟩

/-- The orbit contains at most one state per legal word. Repeated words
    give a return to the original queue by cancellation of earlier steps. -/
theorem step_period (q : Q) (hq : 0 < q.1.length) :
    ∃ L, 0 < L ∧ ∀ k, run step k q = q ↔ L ∣ k := by
  let legal := starts q.1.length (budget q)
  let seen := (List.range (legal.length + 1)).map (fun i => (run step i q).1)
  have sub : seen ⊆ legal := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    obtain ⟨len, b, _⟩ := run_props q hq i
    exact (mem_starts _ _ _).mpr ⟨len, b ▸ Nat.le_add_right _ _⟩
  by_cases ret : ∃ i, 0 < i ∧ run step i q = q
  · obtain ⟨i, hi, eq⟩ := ret
    exact first_return step q i hi eq
  have nd : seen.Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro i j _ _ lt heq
    have eq : run step j q = run step i q := by
      refine Prod.ext heq.symm ?_
      have same := (run_props q hq j).2.1.trans (run_props q hq i).2.1.symm
      change (run step i q).1 = (run step j q).1 at heq
      unfold budget at same
      rw [heq] at same
      exact Nat.add_left_cancel same
    apply ret
    refine ⟨j - i, Nat.sub_pos_of_lt lt, cancel_steps ?_ hq i ?_⟩
    · rwa [(run_props q hq _).1]
    · rw [← run_add, Nat.sub_add_cancel (Nat.le_of_lt lt), eq]
  have le := nd.length_le_of_subset sub
  simp [seen] at le
  omega

private theorem run_stride {α : Type} (f : α → α) (n k : Nat) (x : α) :
    run (run f n) k x = run f (n * k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [run, ih, Nat.mul_succ, Nat.add_comm, run_add]

/-- Sampling every n steps splits one cycle into gcd(n,L) cycles.
    The representatives cover all phases and no two are related by a stride. -/
theorem stride_count {α : Type} (f : α → α) (x : α) (L n : Nat)
    (hl : 0 < L) (hn : 0 < n) (period : ∀ k, run f k x = x ↔ L ∣ k) :
    0 < L / Nat.gcd n L ∧
    (∀ y ∈ orbit f x L, ∀ k, run f (n * k) y = y ↔ L / Nat.gcd n L ∣ k) ∧
    ∃ reps : List α, reps.Nodup ∧ reps.length = Nat.gcd n L ∧
      (∀ r ∈ reps, r ∈ orbit f x L) ∧
      (∀ y ∈ orbit f x L, ∃ r ∈ reps, ∃ t, run f (n * t) r = y) ∧
      (∀ r ∈ reps, ∀ s ∈ reps, ∀ t, run f (n * t) r = s → r = s) := by
  obtain ⟨nd, len, closed, each⟩ := orbit_spec f x L hl period
  have least (k : Nat) (hk : 0 < k) (lt : k < L) (eq : run f k x = x) : False :=
    Nat.not_lt_of_ge (Nat.le_of_dvd hk ((period k).mp eq)) lt
  obtain ⟨pos, ret, short⟩ :=
    exact_stride f x L n hl ((period L).mpr (Nat.dvd_refl L)) least hn
  have retIff : ∀ k, run (run f n) k x = x ↔ L / Nat.gcd n L ∣ k :=
    return_iff (run f n) x _ pos (by rwa [run_stride])
      (fun k hk lt => by rw [run_stride]; exact short k hk lt)
  have all (y : α) (hy : y ∈ orbit f x L) (k : Nat) :
      run (run f n) k y = y ↔ L / Nat.gcd n L ∣ k := by
    rw [run_stride, each y hy, ← period, ← run_stride, retIff]
  obtain ⟨rs, distinct, count, _, members, cover, unique⟩ :=
    orbit_count (run f n) (orbit f x L) _ nd (fun _ hy => run_mem closed hy n) pos all
  rw [len, Nat.div_div_self (Nat.gcd_dvd_right n L) (Nat.ne_of_gt hl)] at count
  refine ⟨pos, ?_, rs, distinct, count, members, ?_, ?_⟩
  · simpa only [run_stride] using all
  · simpa only [run_stride] using cover
  · simpa only [run_stride] using unique

/-- A complete turn visits every position once. Projecting the visit
    orbit to words loses no states because the budget fixes the supply. -/
theorem turn_count (q : Q) (hq : 0 < q.1.length) (L : Nat) (hp : 0 < L)
    (period : ∀ k, run step k q = q ↔ L ∣ k) :
    0 < L / Nat.gcd q.1.length L ∧
    (∀ y ∈ orbit step q L, ∀ k,
      after (budget q) k y.1 = y.1 ↔ L / Nat.gcd q.1.length L ∣ k) ∧
    ∃ reps : List Q, reps.Nodup ∧ reps.length = Nat.gcd q.1.length L ∧
      (∀ r ∈ reps, r ∈ orbit step q L) ∧
      (∀ y ∈ orbit step q L, ∃ r ∈ reps, ∃ t, after (budget q) t r.1 = y.1) ∧
      (∀ r ∈ reps, ∀ s ∈ reps, ∀ t, after (budget q) t r.1 = s.1 → r = s) := by
  obtain ⟨pos, each, rs, nd, size, members, cover, unique⟩ :=
    stride_count step q L q.1.length hp hq period
  have props (y : Q) (hy : y ∈ orbit step q L) :
      y.1.length = q.1.length ∧ budget y = budget q ∧ 0 < y.1.length := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    obtain ⟨len, b, _⟩ := run_props q hq i
    exact ⟨len, b, by rwa [len]⟩
  have project (y : Q) (hy : y ∈ orbit step q L) (k : Nat) :
      after (budget q) k y.1 = (run step (q.1.length * k) y).1 := by
    obtain ⟨len, b, hy'⟩ := props y hy
    rw [← b, after_eq y hy', len]
  refine ⟨pos, ?_, rs, nd, size, members, ?_, ?_⟩
  · intro y hy k
    obtain ⟨len, b, hy'⟩ := props y hy
    rw [← b, after_return y hy', len, each y hy]
  · intro y hy
    obtain ⟨r, hr, t, eq⟩ := cover y hy
    exact ⟨r, hr, t, by rw [project r (members r hr), eq]⟩
  · intro r hr s hs t eq
    rw [project r (members r hr)] at eq
    obtain ⟨_, b, hr'⟩ := props r (members r hr)
    have same := (run_props r hr' (q.1.length * t)).2.1.trans
      (b.trans (props s (members s hs)).2.1.symm)
    unfold budget at same
    rw [eq] at same
    exact unique r hr s hs t (Prod.ext eq (Nat.add_left_cancel same))

end PrimeGeometry.Layers
