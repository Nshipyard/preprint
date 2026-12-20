import Slabs
noncomputable section
namespace Slice.Lattice
open Finset
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 90000
variable {n : Fin 4 → ℕ}
variable [∀ i, NeZero (n i)]
variable {p q : Face n} {e d : Bond n} {k : ZMod (n 3)}
attribute [local instance 2000] decB decF

def bonus (e : Bond n) (k : ZMod (n 3)) (p : Face n) :=
  p.2.val.2=3 ∧ chosen k ((mate e p).1 3)
theorem oneBonus (size : ∀ i, 4 ≤ n i) (he : e ∈ active n k) :
    ((incidence e).filter (bonus e k)).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨a,b,c⟩ := mem_filter.mp hp
  obtain ⟨g,h,j⟩ := mem_filter.mp hq
  have t := act.mp he
  exact extraUnique size t.2 (member.mp a) (member.mp g)
    (time_hit (member.mp a) b t.1).1 (time_hit (member.mp g) h t.1).1 c j

theorem faceCount (size : ∀ i, 4 ≤ n i) (he : e ∈ active n k) (hp : p ∈ incidence e) :
    ((touch incidence (active n k) p).card : ℝ) ≤
      1 + (if p ∈ spatial n k then 3 else 0) + (if bonus e k p then 1 else 0) := by
  have h := member.mp hp
  by_cases ht : p.2.val.2=3
  · have bad : p ∉ spatial n k := by simp [spa,ht]
    rw [if_neg bad,add_zero]
    simp only [bonus,ht,true_and]
    have u := thin he h ht
    split <;> rename_i v <;> simp only [v,if_true,if_false] at u <;> exact_mod_cast u
  have a : p ∈ spatial n k := spa.mpr ⟨ht,by
    rw [← (space_hit h ht).2.2]
    exact (act.mp he).2⟩
  rw [full size a,if_pos a]
  simp [bonus,ht]
  norm_num

theorem cap19 (size : ∀ i, 4 ≤ n i) (k : ZMod (n 3)) :
    Cap incidence (active n k) 19 := by
  intro e he
  have eq : (∑ d ∈ active n k, deg incidence e d) =
      ∑ p ∈ incidence e, ((touch incidence (active n k) p).card : ℝ) := by
    have h := exchange incidence (active n k) (incidence e) (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at h
    rw [← h]
    exact sum_congr rfl fun d _ => by rw [deg,patch,inter_comm]
  rw [eq]
  apply le_trans (sum_le_sum fun p hp => faceCount size he hp)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter]
  have patchEq : (incidence e).filter (fun p => p ∈ spatial n k) = patch incidence (spatial n k) e :=
    by ext; simp [patch]
  rw [patchEq]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  have s : ((incidence e).card : ℝ) ≤ 6 := by exact_mod_cast sixBound e
  have t : ((patch incidence (spatial n k) e).card : ℝ) ≤ 4 := by exact_mod_cast fourBound he
  have b : (((incidence e).filter (bonus e k)).card : ℝ) ≤ 1 := by exact_mod_cast oneBonus size he
  linarith

theorem torusLayout (size : ∀ i, 4 ≤ n i) (k : ZMod (n 3)) :
    Layout incidence (spatial n k) (active n k) where
  cap := cap19 size k
  four _ h := full size h
  load _ h := fourBound h
  unique := by
    intro e _ d _ ne p hp q hq
    exact unique_pair size (member.mp (mem_inter.mp hp).1) (member.mp (mem_inter.mp hp).2)
      (member.mp (mem_inter.mp hq).1) (member.mp (mem_inter.mp hq).2) ne
  matching e _ := ⟨mate e,matchAll size _ e⟩
end Slice.Lattice
