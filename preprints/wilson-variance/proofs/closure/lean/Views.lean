import Drift
noncomputable section
namespace Slice.Lattice
open scoped Classical
open Finset MeasureTheory Quaternion
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
variable {E P : Type}
variable {s : E → Finset P} {z f : P → Fn E} {S : Finset E} {β : ℝ}
variable [Fintype P] (H : Aff s f S) (D : Aff s z S)
abbrev jf := (field H D).jet
theorem energyView (x : Config E) :
    (jf H D).energy x = ∑ e ∈ S, speed s f x e := by
  simp only [Jet.energy,ContinuousMap.sum_apply,ContinuousMap.mul_apply,Fintype.sum_prod_type]
  change (∑ e : S, ∑ a, grad s f e.val a x * grad s f e.val a x) = _
  simp only [← sq]
  exact sum_attach S (speed s f x)
theorem diagView (x : Config E) :
    (jf H D).diagonal x = ∑ e ∈ S, 3*(part s f e x)^2 := by
  simp only [Jet.diagonal,ContinuousMap.sum_apply,ContinuousMap.mul_apply,Fintype.sum_prod_type]
  change (∑ e : S, ∑ _ : Ax, part s f e.val x * part s f e.val x) = _
  simp only [← sq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact sum_attach S (fun e => 3*(part s f e x)^2)

omit [Fintype P] in
theorem pairs_sum (S : Finset E) (F : E → E → ℝ) :
    (∑ e : S, ∑ d : S, F e.val d.val) = ∑ e ∈ S, ∑ d ∈ S, F e d := by
  have h (e : S) : (∑ d : S, F e.val d.val) = ∑ d ∈ S, F e.val d := sum_attach S (F e.val)
  simp_rw [h]
  exact sum_attach S (fun e => ∑ d ∈ S, F e d)
def crossSq (s : E → Finset P) (f : P → Fn E) (x : Config E) (e d : E) :=
  if e=d then (0:ℝ) else ∑ a, ∑ b, (mix s f e a d b x)^2
theorem mixedView (x : Config E) :
    (jf H D).mixedSq x = ∑ e ∈ S, ∑ d ∈ S, crossSq s f x e d := by
  rw [← pairs_sum S (crossSq s f x)]
  simp only [Jet.mixedSq,ContinuousMap.sum_apply,ContinuousMap.mul_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  change (∑ a, ∑ b, ((if e=d then (0 : Fn E) else mix s f e.val a d.val b) x) *
    ((if e=d then (0 : Fn E) else mix s f e.val a d.val b) x)) = _
  by_cases h : e=d
  · simp [h,crossSq]
  simp [h,crossSq,show e.val≠d.val from fun k => h (Subtype.ext k),sq]

omit [Fintype P] in
theorem far_sum (i : Dir S) (m : Dir S → Fn E) (x : Config E) :
    (∑ j ∈ far i, m j) x =
      ∑ d : S, ∑ b, if i.1=d then 0 else m (d,b) x := by
  rw [ContinuousMap.sum_apply,far,sum_filter,Fintype.sum_prod_type]
  exact sum_congr rfl fun d _ => sum_congr rfl fun b _ => by simp [ne_eq,eq_comm]
theorem curveView (x : Config E) :
    (jf H D).curvature x =
    ∑ e ∈ S, ∑ d ∈ S, bill s z x (fun q a => grad s f q a x) e d := by
  let u := fun q a => grad s f q a x
  rw [← pairs_sum S (bill s z x u)]
  simp only [Jet.curvature,ContinuousMap.sum_apply,ContinuousMap.mul_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  let A (a : Ax) (d : S) (b : Ax) := u d.val b * mix s z e.val a d.val b x
  have split (a : Ax) :
      (jf H D).g (e,a) x * (jf H D).C (e,a) x =
      ∑ d : S, if e=d then (u e.val a)^2*part s z e.val x
        else -(∑ b, u e.val a * A a d b) := by
    change u e.val a * ((field H D).force (e,a) x) = _
    unfold Local.force
    rw [ContinuousMap.sub_apply,ContinuousMap.mul_apply]
    change u e.val a * (u e.val a * part s z e.val x - (∑ j ∈ far (e,a), (field H D).g j * (field H D).j (e,a) j) x) = _
    rw [far_sum (e,a)]
    simp only [ContinuousMap.mul_apply]
    change u e.val a * (u e.val a * part s z e.val x -
      ∑ d : S, ∑ b, if e=d then 0 else A a d b) = _
    rw [mul_sub,mul_sum]
    have eq : u e.val a*(u e.val a*part s z e.val x) =
        ∑ d : S, if e=d then (u e.val a)^2*part s z e.val x else 0 := by
      rw [sum_ite_eq,if_pos (mem_univ _)]
      ring
    rw [eq,← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    by_cases h : e=d <;> simp [h,mul_sum]
  simp_rw [split]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : e=d
  · simp [h,bill,en,← sum_mul]
  simp only [if_neg h,bill,if_neg (show e.val≠d.val from fun k => h (Subtype.ext k)),
    sum_neg_distrib,A,mul_assoc]
end Slice.Lattice
