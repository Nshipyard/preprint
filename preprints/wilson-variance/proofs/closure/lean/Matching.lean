import Seams
noncomputable section
namespace Slice.Lattice
open Finset
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 90000
variable {n : Fin 4 → ℕ}
variable {p q : Face n} {e d : Bond n} {i j k : Fin 4} {x y z : Sites n}
theorem triangle (size : ∀ i, 4 ≤ n i) (a : Jump x y i) (b : Jump x z j) (g : Jump y z k) :
    False := by
  have r : i=j := by
    by_contra n
    have u : k=i := by
      by_contra h
      exact changeAt size a ((fixed b (Ne.symm n)).trans (fixed g h).symm)
    exact changeAt size b ((fixed a n).trans (fixed g (by rwa [u])))
  subst j
  have t : i=k := by
    by_contra n
    have r := changeAt size g
    exact r ((fixed a n).symm.trans (fixed b n))
  subst k
  rcases a with a|a <;> rcases b with b|b
  · exact changeAt size g (by rw [a,b])
  · rcases g with c|c
    · exact three size i z (by rw [← b,← a,← c])
    exact moved size x i (by rw [← a,c,← b])
  · rcases g with c|c
    · exact moved size x i (by rw [← b,c,← a])
    exact three size i y (by rw [← a,← b,← c])
  exact changeAt size g (by rw [step_inj (a.symm.trans b)])
def mate (e : Bond n) (p : Face n) : Bond n :=
   (if e.1=p.1 then step p.1 (side p e.2) else p.1,e.2)
theorem mate_spec (size : ∀ i, 4 ≤ n i) (h : Hit e p) :
    Hit (mate e p) p ∧ mate e p ≠ e ∧ Jump e.1 (mate e p).1 (side p e.2) := by
  obtain ⟨a,b⟩ := desc h
  by_cases g : e.1=p.1
  · rw [mate,if_pos g]
    refine ⟨mkHit a (Or.inr rfl),?_,Or.inl (by rw [g])⟩
    exact fun u => moved size p.1 _ ((congrArg Prod.fst u).trans g)
  rw [mate,if_neg g]
  exact ⟨mkHit a (Or.inl rfl),fun u => g (congrArg Prod.fst u.symm),Or.inr (b.resolve_left g)⟩

theorem independent (size : ∀ i, 4 ≤ n i) (a : Hit e p) (b : Hit e q)
    (ne : mate e p ≠ mate e q) {r : Face n} (hp : Hit (mate e p) r) (hq : Hit (mate e q) r) :
    False :=
  triangle size (mate_spec size a).2.2 (mate_spec size b).2.2 (parallel hp hq ne rfl)
theorem coded (a : Hit e p) (b : Hit e q) (h : side p e.2=side q e.2)
    (u : e.1=p.1 ↔ e.1=q.1) : p=q := by
  obtain ⟨i,j⟩ := desc a
  obtain ⟨k,l⟩ := desc b
  rw [h] at i j
  apply from_pair i k
  by_cases t : e.1=p.1
  · exact t.symm.trans (u.mp t)
  exact step_inj ((j.resolve_left t).symm.trans (l.resolve_left (mt u.mpr t)))

variable [∀ i, NeZero (n i)]
def incidence (e : Bond n) := univ.filter (Hit e)
@[simp] theorem member : p ∈ incidence e ↔ Hit e p := by simp [incidence]
omit [∀ i, NeZero (n i)] in
theorem capacity (U : Finset (Face n)) (R : Finset (Fin 4))
    (a : ∀ p ∈ U, Hit e p) (r : ∀ p ∈ U, side p e.2 ∈ R) :
    U.card ≤ R.card*2 := by
  let key := fun p : Face n => (side p e.2,decide (e.1=p.1))
  have h : U.card ≤ (R ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn key
    · exact fun p hp => mem_product.mpr ⟨r p hp,mem_univ _⟩
    intro p hp q hq h
    have eq := congrArg (fun v => v.2) h
    change decide (e.1=p.1) = decide (e.1=q.1) at eq
    exact coded (a p hp) (a q hq) (congrArg Prod.fst h) (by simpa using eq)
  simpa using h
theorem sixBound (e : Bond n) : (incidence e).card ≤ 6 := by
  apply le_trans (capacity (e:=e) (incidence e) (univ.erase e.2)
    (fun _ hp => member.mp hp) (fun _ hp => mem_erase.mpr ⟨(side_ne (member.mp hp)).symm,mem_univ _⟩))
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
local instance (priority:=2000) decB {m : Fin 4 → ℕ} : DecidableEq (Bond m) := Classical.typeDecidableEq _
local instance (priority:=2000) decF {m : Fin 4 → ℕ} : DecidableEq (Face m) := Classical.typeDecidableEq _
theorem matchAll (size : ∀ i, 4 ≤ n i) (B : Finset (Face n)) (e : Bond n) :
    Matching incidence e B (mate e) := by
  constructor
  · intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact (mate_spec size (member.mp (mem_inter.mp hp).1)).2.1
  · intro p hp
    have h := member.mp (mem_inter.mp hp).1
    obtain ⟨g,u,_⟩ := mate_spec size h
    ext q
    simp only [mem_inter,member,mem_singleton]
    exact ⟨fun t => unique_pair size t.1 t.2 g h u,fun eq => eq.symm ▸ And.intro g h⟩
  · intro d hd j hj ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    exact independent size (member.mp (mem_inter.mp hp).1) (member.mp (mem_inter.mp hq).1)
      ne (member.mp (mem_inter.mp hr).1) (member.mp (mem_inter.mp hr).2)
  exact fun d _ => sixBound d
end Slice.Lattice
