import ReadingReverse
import ReadingTransport
import ReadingMotion

/-!
# The only possible location of an upward jump

Write b and z for the largest raise and repeat. The only potentially
height-sensitive rival transfers 2b−1 units from two tied raises to
one maximum repeat. It fits at position b−1 exactly when k+2 ≥ 3b+z.
-/

namespace PrimeGeometry.Squares.ReadingLocation

open ReadingChange ReadingSharp ReadingWindows

variable {k l b z p : Nat} {H V h v P Q : List Nat}

private theorem cap_cons (j x : Nat) (xs : List Nat) :
    capped j (x::xs) = min j x + capped j xs := by simp [capped]

private theorem cap_truncate {c : Nat} (v : List Nat) (le : c ≤ z) :
    capped c (v.map (min z)) = capped c v := by
  induction v with
  | nil => rfl
  | cons x v ih => rw [List.map_cons, cap_cons, cap_cons, ih]; omega

/-- After truncation the late readings determine the whole repeat list.
    Only copies at the top can have been extended. -/
theorem truncated (pv : Pos V) (vt : Top z V) (av : Pos v) (late : Late V Q)
    (incl : z ∈ Q) (limit : ∀ c ∈ Q, c ≤ z)
    (eq : ∀ c ∈ Q, capped c v = capped c V) :
    (v.map (min z)).Perm V := by
  have mass := (eq z incl).trans (ReadingExtension.full vt.2)
  apply capped_sufficient (show (v.map (min z)).sum = V.sum from mass) pv
  · intro x mx
    obtain ⟨y, my, rfl⟩ := List.mem_map.mp mx
    have := av _ my
    have := pv _ vt.1
    omega
  · intro w win
    obtain ⟨j, mj, inside⟩ := late _ win
    exact ⟨j, inside, (cap_truncate v (limit j mj)).trans (eq j mj)⟩

/-- Each copy of z in the truncated list can contribute at most
    the amount by which the new cap exceeds z. -/
theorem extra (v : List Nat) (z j : Nat) :
    capped j v ≤ capped z v + (v.map (min z)).count z * (j-z) := by
  induction v with
  | nil => simp [capped]
  | cons x v ih =>
    rw [cap_cons, cap_cons, List.map_cons, List.count_cons]
    simp only [beq_iff_eq]
    split
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · rw [Nat.add_zero]; omega

/-- When the maximum repeat is unique, a lossless rival must be
    able to fit the entire transfer on that repeat. -/
theorem needed {t : List Nat} (fit : H.sum+V.sum ≤ k)
    (pv : Pos V) (vt : Top z V) (unique : V.count z = 1)
    (small : ∀ i ∈ P, i ≤ H.sum) (last : p ∈ P)
    (late : Late V Q) (incl : z ∈ Q) (limit : ∀ c ∈ Q, c ≤ z)
    (cost : h.sum+v.sum = H.sum+V.sum) (av : Pos v) (more : V.sum < v.sum)
    (grow : h.sum ≤ t.sum) (lossless : Lossless H P t)
    (matchAll : ∀ i ∈ tests k P Q, offset k h v i = offset k H V i) :
    H.sum-t.sum ≤ k-p-z := by
  have eq (c : Nat) (m : c ∈ Q) : capped c v = capped c V := by
    have lo := Nat.le_trans (limit c m) (cost_le vt.1)
    apply (ReadingExtension.late_iff fit cost (Nat.le_of_lt more) lo).mp
    exact matchAll _ (List.mem_append_right _ (List.mem_map_of_mem m))
  have window := truncated pv vt av late incl limit eq
  have bound := extra v z (k-p)
  rw [window.count_eq, unique, Nat.one_mul, eq z incl, ReadingExtension.full vt.2] at bound
  have room := ReadingExtension.room fit cost grow small
    (fun i m => matchAll i (List.mem_append_left _ m)) (Or.inr last) lossless
  omega

private theorem two (top : Top b H) (both : H.count b = 2) : 2*b ≤ H.sum := by
  have again : b ∈ H.erase b := by
    rw [← List.count_pos_iff, List.count_erase_self]
    omega
  have twice := ((List.perm_cons_erase top.1).trans ((List.perm_cons_erase again).cons b)).sum_nat
  rw [List.sum_cons, List.sum_cons] at twice
  omega

/-- Outside the single threshold crossing, every matching rival with
    more repeat mass produces a matching rival at the other height. -/
theorem transfer (fit : H.sum+V.sum ≤ k) (room : H.sum+V.sum ≤ l)
    (ph : Pos H) (pv : Pos V) (top : Top b H) (vt : Top z V)
    (safe : H.count b = 2 → Twins V (z-1) → 3*b+z ≤ k+2 → 3*b+z ≤ l+2) :
    ReadingMotion.Transfer k l H V := by
  intro P Q d late active cap dT shape incl limit id h v cost ah av matchAll
  apply Nat.le_of_not_gt
  intro more
  have pb := ph _ top.1
  have pz := pv _ vt.1
  have bA := cost_le top.1
  have zT := cost_le vt.1
  have dz : d = z := by
    have := cap _ vt.1
    rcases shape with eq | ⟨mem, _⟩
    · omega
    · have := vt.2 d mem
      omega
  subst d
  have maximal (i : Nat) (m : i ∈ P) : i ≤ b-1 := by
    obtain ⟨a, ma, lt⟩ := active i m
    have := top.2 _ ma
    omega
  obtain ⟨t, pt, grow, save, same⟩ :=
    ReadingExtension.strip_early ReadingTransport.strip fit ph active cost ah more
      (fun i m => matchAll i (List.mem_append_left _ m))
  have impossible (u : List Nat) (pu : Pos u) (less : u.sum < H.sum) (lossless : Lossless H P u)
      (split : H.sum-u.sum ≤ 2*(l-(b-1)-z))
      (single : V.count z = 1 → H.sum-u.sum ≤ l-(b-1)-z) : False := by
    obtain ⟨w, pw, sum, bounded, matchW⟩ := ReadingReverse.place pv vt.2 (Or.inr vt.1)
      (B := l-(b-1)) (s := H.sum-u.sum) ⟨by omega, by omega, split, single⟩
    have budget : u.sum+w.sum = H.sum+V.sum := by omega
    have agree := ReadingExtension.match_tests room (by omega) maximal
      (fun c m => Nat.le_trans (limit c m) zT) budget (by omega) lossless bounded
      (fun c m => matchW c (limit c m))
    have := (id.2 u w budget pu pw agree).2.sum_nat
    omega
  rcases ReadingTransport.one_or_two ph pt save same active top with
    ⟨u, pu, unit, lossless⟩ | ⟨last, both, shift⟩
  · exact impossible u pu (by omega) lossless (by omega) (by omega)
  · have twice := two top both
    apply impossible t pt save same (by omega)
    intro unique
    have required := needed fit pv vt unique
      (fun i m => by have := maximal i m; omega) last late incl limit cost av more grow same matchAll
    have tw : Twins V (z-1) := by
      rcases shape with e | ⟨_,many | ⟨_,_,tw⟩⟩
      · omega
      · omega
      · exact tw
    have := safe both tw (by omega)
    omega

end PrimeGeometry.Squares.ReadingLocation
