import Matching
noncomputable section
namespace Slice.Lattice
open Finset
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 90000
variable {n : Fin 4 → ℕ}
variable [∀ i, NeZero (n i)]
variable {p q : Face n} {e d : Bond n} {k : ZMod (n 3)}
def chosen {m : ℕ} (k a : ZMod m) := a=0 ∨ a+k=0
def active (n : Fin 4 → ℕ) [∀ i, NeZero (n i)] (k : ZMod (n 3)) :=
  univ.filter (fun e : Bond n => e.2 ≠ 3 ∧ chosen k (e.1 3))
def spatial (n : Fin 4 → ℕ) [∀ i, NeZero (n i)] (k : ZMod (n 3)) :=
  univ.filter (fun p : Face n => p.2.val.2 ≠ 3 ∧ chosen k (p.1 3))
theorem act : e ∈ active n k ↔ e.2≠3 ∧ chosen k (e.1 3) := by simp [active]
theorem spa : p ∈ spatial n k ↔ p.2.val.2≠3 ∧ chosen k (p.1 3) := by simp [spatial]

omit [∀ i, NeZero (n i)] in
theorem space_hit (a : Hit e p) (h : p.2.val.2≠3) :
    e.2≠3 ∧ side p e.2 ≠ 3 ∧ e.1 3=p.1 3 := by
  obtain ⟨u,v⟩ := desc a
  have z := p.2.property
  unfold pair at u
  have ne : side p e.2≠3 := by omega
  refine ⟨by omega,ne,?_⟩
  rcases v with v|v <;> simp [v,step,ne]
omit [∀ i, NeZero (n i)] in
theorem time_hit (a : Hit e p) (ht : p.2.val.2=3) (ne : e.2 ≠ 3) :
    side p e.2 = 3 ∧ p.2.val.1 = e.2 := by
  have t := (desc a).1
  unfold pair at t
  omega

theorem full (size : ∀ i, 4 ≤ n i) (hp : p ∈ spatial n k) :
    (touch incidence (active n k) p).card = 4 := by
  have eq : touch incidence (active n k) p = univ.image (square p) := by
    ext d
    simp only [touch,mem_filter,member,mem_image,mem_univ,true_and]
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    obtain ⟨a,b⟩ := spa.mp hp
    obtain ⟨u,_,v⟩ := space_hit h a
    rw [act,v]
    exact ⟨u,b⟩
  rw [eq,card_image_of_injective _ (noRepeat size p),card_univ,Fintype.card_fin]

attribute [local instance 2000] decB decF
theorem fourBound (he : e ∈ active n k) :
    (patch incidence (spatial n k) e).card ≤ 4 := by
  have h := (act.mp he).1
  apply le_trans (capacity (e:=e) (patch incidence (spatial n k) e) ((univ.erase e.2).erase 3)
    (fun _ hp => member.mp (mem_inter.mp hp).1) ?_)
  · rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩),card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
  intro p hp
  have u := member.mp (mem_inter.mp hp).1
  have t := space_hit u (spa.mp (mem_inter.mp hp).2).1
  exact mem_erase.mpr ⟨t.2.1,mem_erase.mpr ⟨(side_ne u).symm,mem_univ _⟩⟩

omit [∀ i, NeZero (n i)] in
theorem third {m : ℕ} {k a b c : ZMod m} (ha : chosen k a) (hb : chosen k b) (hc : chosen k c)
    (ab : a≠b) (ac : a≠c) : b=c := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc
  all_goals first | exact hb.trans hc.symm | exact add_right_cancel (hb.trans hc.symm) |
    exact (ab (ha.trans hb.symm)).elim | exact (ac (ha.trans hc.symm)).elim |
    exact (ab (add_right_cancel (ha.trans hb.symm))).elim |
    exact (ac (add_right_cancel (ha.trans hc.symm))).elim

omit [∀ i, NeZero (n i)] in
theorem extraUnique (size : ∀ i, 4 ≤ n i) (t : chosen k (e.1 3))
    (h : Hit e p) (g : Hit e q) (a : side p e.2=3) (b : side q e.2=3)
    (v : chosen k ((mate e p).1 3)) (u : chosen k ((mate e q).1 3)) : p=q := by
  obtain ⟨r,l,j⟩ := mate_spec size h
  obtain ⟨s,_,i⟩ := mate_spec size g
  rw [a] at j
  rw [b] at i
  have eq := third t v u (changeAt size j) (changeAt size i)
  have m : mate e p = mate e q := by
    refine Prod.ext (funext fun d => ?_) rfl
    by_cases z : 3=d
    · exact z ▸ eq
    exact (fixed j z).symm.trans (fixed i z)
  rw [← m] at s
  exact unique_pair size r h s g l

theorem thin (he : e ∈ active n k) (h : Hit e p) (t : p.2.val.2=3) :
    (touch incidence (active n k) p).card ≤
      1 + (if chosen k ((mate e p).1 3) then 1 else 0) := by
  have g := time_hit h t (act.mp he).1
  have a := (desc h).2
  have only (d : Bond n) (hd : d ∈ touch incidence (active n k) p) :
      d=e ∨ (d=mate e p ∧ chosen k ((mate e p).1 3)) := by
    have v := act.mp (mem_filter.mp hd).1
    have w := member.mp (mem_filter.mp hd).2
    have eq := (time_hit w t v.1).2.symm.trans g.2
    have r := (desc w).2
    rw [eq] at r
    suffices d=e ∨ d=mate e p by
      rcases this with q|q
      · exact Or.inl q
      exact Or.inr ⟨q,by rw [← q];exact v.2⟩
    by_cases m : e.1=p.1
    · simp only [mate,if_pos m]
      exact r.imp (fun z => Prod.ext (z.trans m.symm) eq) (fun z => Prod.ext z eq)
    simp only [mate,if_neg m]
    exact r.symm.imp (fun z => Prod.ext (z.trans (a.resolve_left m).symm) eq)
      (fun z => Prod.ext z eq)
  split
  next h =>
    apply le_trans (b:= ({e,mate e p} : Finset _).card) (card_le_card _)
    · exact (card_insert_le _ _).trans (by simp)
    exact fun d hd => mem_insert.mpr ((only d hd).imp_right (fun r => mem_singleton.mpr r.1))
  next h =>
    apply le_trans (b:= ({e} : Finset _).card) (card_le_card _)
    · simp
    exact fun d hd => mem_singleton.mpr ((only d hd).resolve_right (fun t => h t.2))
end Slice.Lattice
