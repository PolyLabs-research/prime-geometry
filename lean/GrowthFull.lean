import GrowthRaw
import GrowthWitness

/-!
# One spacing label suffices for each partition maximum

At a layer carrying extras, put them all into a single gap. This
realizes the full spacing period. At each lift both visit statistics
scale by the same integer, so every other period for those columns
divides the full one. This divisibility survives sampling by turns.
-/

namespace PrimeGeometry.Layers
open PrimeGeometry.Patterns PrimeGeometry.Stride

def fullLabel (n : Nat) : List Nat → Label
  | [] => []
  | H :: cs =>
    let h := n+1-2*H
    (H, if cs.headD 0 < H then h else 1) :: fullLabel h cs

/-- Put all M extras at the first of the h gaps. -/
private def firstGap (h M : Nat) := M :: List.replicate (h-1) 0

private theorem firstGap_mem (h H A : Nat) (hh : 0 < h) :
    firstGap h (H-A) ∈ exactPatterns h (H-A) (if A < H then h else 1) := by
  let m := firstGap h (H-A)
  have len : m.length = h := by simp [m,firstGap,Nat.sub_add_cancel hh]
  have sum : m.sum = H-A := by simp [m,firstGap,List.sum_replicate_nat]
  split
  next pos =>
    refine (mem_exactPatterns _ _ _ m hh).mpr ⟨len,sum,?_⟩
    refine return_iff rot m h hh (by rw [← len]; exact run_rot_length _) ?_
    intro i hi lt back
    have shift := run_rot_prefix (m.take i) (m.drop i)
    rw [List.take_append_drop, List.length_take_of_le (by omega), back] at shift
    have eq := congrArg List.head? shift
    unfold m firstGap at eq
    rw [List.head?_cons, List.head?_append, List.drop_cons hi, List.drop_replicate,
      List.head?_replicate, ite_eq_right (show h-1-(i-1) ≠ 0 by omega)] at eq
    exact Nat.ne_of_gt (Nat.sub_pos_of_lt pos) (Option.some.inj eq)
  next neg =>
    refine (mem_exactPatterns _ _ _ m Nat.zero_lt_one).mpr ⟨len,sum,?_⟩
    refine return_iff rot m 1 Nat.zero_lt_one ?_ (by intros; omega)
    unfold m firstGap
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt neg)]
    change List.replicate (h-1) 0 ++ [0] = 0 :: List.replicate (h-1) 0
    rw [← List.replicate_succ', List.replicate_succ]

/-- An explicit starting queue for the full spacing label. -/
def fullQueue (n : Nat) : List Nat → Q
  | [] => (List.replicate n false,0)
  | H :: cs =>
    let h := n+1-2*H
    expand (fullQueue h cs, firstGap h (H-cs.headD 0))

/-- Each expansion starts at the chosen cut, so no shift of the
    reconstructed queue is needed. -/
theorem fullQueue_family (n : Nat) (cs : List Nat) (ha : Valid n (fullLabel n cs)) :
    Family n (fullLabel n cs) (fullQueue n cs) := by
  induction cs generalizing n with
  | nil => rfl
  | cons H cs ih =>
    let h := n+1-2*H
    have height : top (fullLabel h cs) = cs.headD 0 := by cases cs <;> rfl
    rw [fullLabel,Valid] at ha
    obtain ⟨_,room,_,_,tail⟩ := ha
    rw [fullLabel,Family]
    refine ⟨(fullQueue h cs,firstGap h (H-cs.headD 0)),ih h tail,?_,0,rfl⟩
    rw [height]
    exact firstGap_mem h H _ (Nat.sub_pos_of_lt room)

/-- All feasible local periods divide the chosen one, which itself
    gives at least one indexed pattern. -/
private theorem choose_full (h H A d : Nat) (hh : 0 < h) (dv : d ∣ h)
    (count : 0 < indexedCount h (H-A) d) :
    let e := if A < H then h else 1
    e ∣ h ∧ d ∣ e ∧ 0 < indexedCount h (H-A) e := by
  dsimp only
  split
  next active =>
    refine ⟨Nat.dvd_refl _,dv,?_⟩
    rw [indexedCount_eq _ _ _ hh (Nat.dvd_refl h)]
    have hm := firstGap_mem h H A hh
    rw [ite_eq_left active] at hm
    exact List.length_pos_of_mem hm
  · have zero : H-A = 0 := by omega
    rw [zero] at count ⊢
    have hd := zero_gap_period h d hh dv count
    subst d
    exact ⟨Nat.one_dvd _,Nat.dvd_refl _,count⟩

/-- Enlarging the joint period multiplies both the mandatory and
    extra insertions by the same factor. -/
private theorem restore_multiple (h M d e : Nat) (s t : Stats)
    (hp : 0 < s.period) (de : d ∣ e) (marks : h ∣ Nat.lcm s.period d * M)
    (mult : ∃ c, t.period = c*s.period ∧ t.descents = c*s.descents) :
    ∃ q, (restore h M e t).period = q*(restore h M d s).period ∧
      (restore h M e t).descents = q*(restore h M d s).descents := by
  obtain ⟨c,cp,cr⟩ := mult
  let P := Nat.lcm s.period d
  let Q := Nat.lcm t.period e
  have periods : s.period ∣ t.period := by rw [cp]; exact Nat.dvd_mul_left _ _
  have joint : P ∣ Q := Nat.lcm_dvd
    (Nat.dvd_trans periods (Nat.dvd_lcm_left _ _))
    (Nat.dvd_trans de (Nat.dvd_lcm_right _ _))
  obtain ⟨q,hq⟩ := joint
  have eq : Q = q*P := by rw [hq,Nat.mul_comm]
  have ratio : Q/t.period*c = q*(P/s.period) := by
    apply Nat.mul_right_cancel hp
    rw [Nat.mul_assoc, ← cp, Nat.div_mul_cancel (Nat.dvd_lcm_left _ _),
      Nat.mul_assoc, Nat.div_mul_cancel (Nat.dvd_lcm_left _ _)]
    exact eq
  have ins : (restore h M e t).descents = q*(restore h M d s).descents := by
    change Q/t.period*t.descents + Q*M/h = q*(P/s.period*s.descents + P*M/h)
    rw [cr,← Nat.mul_assoc,ratio,Nat.mul_add q,← Nat.mul_div_assoc q marks]
    rw [eq,Nat.mul_assoc q P M,Nat.mul_assoc]
  refine ⟨q,?_,ins⟩
  change Q + 2*(restore h M e t).descents = q*(P + 2*(restore h M d s).descents)
  rw [eq,ins,Nat.mul_add q,Nat.mul_left_comm 2]

private theorem full_visit (n : Nat) (a : Label) (ha : Valid n a)
    (pos : 0 < (census n a).cycles) :
    let f := fullLabel n (columns a)
    Valid n f ∧ columns f = columns a ∧ 0 < (census n f).cycles ∧
    ∃ c, (census n f).period = c*(census n a).period ∧
      (census n f).descents = c*(census n a).descents := by
  induction a generalizing n with
  | nil => exact ⟨ha,rfl,pos,1,rfl,rfl⟩
  | cons p a ih =>
    obtain ⟨H,d⟩ := p
    obtain ⟨high,room,order,dv,tail⟩ := ha
    let h := n+1-2*H
    let f := fullLabel h (columns a)
    let s := census h a
    let t := census h f
    let M := H-top a
    let e := if top a < H then h else 1
    have hh : 0 < h := Nat.sub_pos_of_lt room
    obtain ⟨vf,cf,pf,mult⟩ := ih h tail (shorter_cycles n H d a pos)
    have same : top f = top a := congrArg (fun cs => cs.headD 0) cf
    rw [census] at pos
    have count : 0 < indexedCount h M d :=
      Nat.pos_of_mul_pos_left (Nat.pos_of_div_pos (Nat.pos_of_mul_pos_left pos))
    obtain ⟨eh,de,ce⟩ := choose_full h H (top a) d hh dv count
    have he : 0 < e := Nat.pos_of_dvd_of_pos eh hh
    have hp : 0 < t.period := census_pos h f vf
    change Valid n ((H,e)::f) ∧ H :: columns f = H :: columns a ∧
      0 < (census n ((H,e)::f)).cycles ∧ _
    refine ⟨⟨high,room,by rw [same]; exact order,eh,vf⟩,congrArg (H :: ·) cf,?_,?_⟩
    · rw [census,same]
      exact Nat.mul_pos pf (Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hp ce)
        (copies_dvd h M e _ hh he)) (Nat.lcm_pos hp he))
    · change ∃ c, (census n ((H,e)::f)).period = c*(census n ((H,d)::a)).period ∧
        (census n ((H,e)::f)).descents = c*(census n ((H,d)::a)).descents
      rw [census,census,same]
      exact restore_multiple h M d e s t (census_pos _ _ tail) de
        (marks_div h M d s hh dv pos) mult

/-- The full label is realized, with a first turn period divisible by
    every first turn period with the same column heights. -/
theorem full_max (n : Nat) (a : Label) (ha : Valid n a) (pos : 0 < (census n a).cycles) :
    let f := fullLabel n (columns a)
    Valid n f ∧ columns f = columns a ∧ 0 < (census n f).cycles ∧
      turnPeriod n (census n a) ∣ turnPeriod n (census n f) := by
  obtain ⟨vf,cf,pf,c,per,_⟩ := full_visit n a ha pos
  refine ⟨vf,cf,pf,?_⟩
  have hn := (family_count n a ha).width
  have stride (s : Stats) : n * turnPeriod n s = Nat.lcm n s.period := by
    rw [turnPeriod,Nat.lcm_eq_mul_div,Nat.mul_div_assoc n (Nat.gcd_dvd_right _ _)]
  apply Nat.dvd_of_mul_dvd_mul_left hn
  rw [stride,stride]
  have dvd : (census n a).period ∣ (census n (fullLabel n (columns a))).period := by
    rw [per]
    exact Nat.dvd_mul_left _ _
  exact Nat.lcm_dvd (Nat.dvd_lcm_left _ _) (Nat.dvd_trans dvd (Nat.dvd_lcm_right _ _))

end PrimeGeometry.Layers
