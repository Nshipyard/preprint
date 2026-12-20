import Spin
noncomputable section
namespace Slice.Lattice
open scoped Classical
open Finset MeasureTheory Quaternion
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
variable {E P : Type}
variable {e d : E} {f g : Fn E}
def UnitH (e : E) (f : Fn E) := ∀ x, ∃ w : Q.H, Q.ns w=1 ∧
  ∀ q : G, f (move e q x) = (q.val*w).re
theorem UnitH.harm (h : UnitH e f) : Harm e f := by
  intro x; obtain ⟨w,_,v⟩ := h x; exact ⟨w,v⟩
theorem UnitH.other (h : UnitH e f) (hd : d≠e) (a : Ax) : UnitH e (T d a f) := by
  intro x
  obtain ⟨w,u,hw⟩ := h (move d (basisG a) x)
  exact ⟨w,u,fun q => by change f (move d _ _) = _; rw [moves hd,hw]⟩
theorem unit_frame (h : UnitH e f) (x : Config E) :
    ∑ a, (T e a f x)^2 = 1 - f x ^ 2 := by
  obtain ⟨w,hw,hq⟩ := h x
  have r := Q.frame w
  rw [hw] at r
  rw [Harm.atOne x w hq,← r]
  simp only [T,ContinuousMap.coe_mk,hq,Fin.sum_univ_three]
  rfl
theorem UnitH.sq (h : UnitH e f) (x : Config E) : f x^2 ≤ 1 := by
  have s : 0 ≤ ∑ a, (T e a f x)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  linarith [unit_frame h x]
theorem block (h : UnitH e f) (j : UnitH d f) (hd : d≠e) (x : Config E) :
    (∑ a, ∑ b, (T d b (T e a f) x)^2) = 2 + f x ^ 2 := by
  simp_rw [fun a => unit_frame (j.other hd.symm a) x]
  rw [sum_sub_distrib,unit_frame h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num; ring
theorem axes_dot (h : Harm e f) (j : Harm e g) (q : G) (x : Config E) :
    let y := move e q x
    f y*g y + (∑ a, T e a f y*T e a g y) =
    f x*g x + (∑ a, T e a f x*T e a g x) := by
  obtain ⟨w,hw⟩ := h x
  obtain ⟨v,hv⟩ := j x
  have a (w v : Q.H) : w.re*v.re + ∑ b, (gen b*w).re*(gen b*v).re =
      (Q.ns (w+v)-Q.ns w-Q.ns v)/2 := by
    rw [Fin.sum_univ_three,← Q.invariantDot]
    change _ + ((Q.i*w).re*(Q.i*v).re + (Q.j*w).re*(Q.j*v).re + (Q.k*w).re*(Q.k*v).re) = _
    ring
  have mul (b : Ax) (u : Q.H) : ((basisG b * q : G).val*u).re = (gen b*(q.val*u)).re := by
    change (gen b*q.val*u).re=_
    rw [mul_assoc]
  simp only [T,ContinuousMap.coe_mk,move_mul,hw,hv,Harm.atOne x w hw,Harm.atOne x v hv,mul]
  exact (a (q.val*w) (q.val*v)).trans ((Q.frameDot q.val w v (ns_one q)).trans (a w v).symm)
theorem Harm.add (h : Harm e f) (j : Harm e g) : Harm e (f+g) := by
  intro x
  obtain ⟨w,hw⟩ := h x
  obtain ⟨v,hv⟩ := j x
  refine ⟨w+v,fun q => ?_⟩
  rw [ContinuousMap.add_apply,hw,hv,mul_add,Quaternion.re_add]
theorem Harm.scale (h : Harm e f) (c : ℝ) : Harm e (c • f) := by
  intro x
  obtain ⟨w,hw⟩ := h x
  refine ⟨c • w,fun q => ?_⟩
  simp [hw]
theorem zeroH (e : E) : Harm e 0 := by
  intro x; exact ⟨0,fun q => by simp⟩
theorem unitWord (p : Fin 4 → E) (inj : Function.Injective p) (a : Fin 4) :
    UnitH (p a) (trace p) := by
  intro x
  suffices ∃ w : G, ∀ q : G, word p (move (p a) q x) = q*w ∨
      word p (move (p a) q x) = (q*w)⁻¹ ∨
      ∃ u v : G, word p (move (p a) q x) = u*v ∧ (v*u=q*w ∨ v*u=(q*w)⁻¹) by
    obtain ⟨w,h⟩ := this
    have rev (z : G) : ((z⁻¹ : G).val).re = z.val.re := by
      change (z.val⁻¹).re=_
      rw [Quaternion.inv_def,Quaternion.normSq_eq_norm_mul_self,show ‖z.val‖=1 by simp]
      simp
    refine ⟨w.val,ns_one w,fun q => ?_⟩
    change (word p _).val.re = (q*w : G).val.re
    rcases h q with r|r|⟨u,v,r,s⟩
    · rw [r]
    · rw [r,rev]
    rw [r,show (u*v : G).val.re = (v*u : G).val.re from Q.cycle u.val v.val]
    rcases s with s|s
    · rw [s]
    rw [s,rev]
  fin_cases a
  · exact ⟨word p x,fun q => Or.inl (wordFirst p inj x q)⟩
  · refine ⟨x (p 1)*(x (p 2))⁻¹*(x (p 3))⁻¹*x (p 0),fun q =>
      Or.inr (Or.inr ⟨x (p 0),q*x (p 1)*(x (p 2))⁻¹*(x (p 3))⁻¹,?_,Or.inl ?_⟩)⟩ <;>
      simp [move,changeOne,word,inj.eq_iff,mul_assoc]
  · refine ⟨((x (p 3))⁻¹*x (p 0)*x (p 1)*(x (p 2))⁻¹)⁻¹,fun q =>
      Or.inr (Or.inr ⟨x (p 0)*x (p 1)*(x (p 2))⁻¹*q⁻¹,(x (p 3))⁻¹,?_,Or.inr ?_⟩)⟩ <;>
      simp [move,changeOne,word,inj.eq_iff,mul_assoc]
  · exact ⟨(word p x)⁻¹,fun q => Or.inr (Or.inl (by simp [move,changeOne,word,inj.eq_iff,mul_assoc]))⟩
end Slice.Lattice
