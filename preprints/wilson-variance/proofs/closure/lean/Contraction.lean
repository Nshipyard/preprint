import Frame
noncomputable section
namespace Slice.Lattice
open scoped Classical
open Finset MeasureTheory Quaternion
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
variable {E P : Type}
variable {e d : E} {f : Fn E}
def en (v : Ax → ℝ) := ∑ a, v a ^ 2
theorem normalized (v : Ax → ℝ) (hv : 0 < en v) :
    ∃ (q : G) (r : ℝ), r^2 = en v ∧ ∀ w : Q.H,
      ∑ a, v a * (gen a*w).re = r * (q.val*w).re := by
  let r := Real.sqrt (en v)
  have hr : r^2 = en v := Real.sq_sqrt hv.le
  have hp : 0 < r := Real.sqrt_pos.mpr hv
  let u : Q.H := ⟨0,v 0/r,v 1/r,v 2/r⟩
  have h : Q.ns u=1 := by
    norm_num [Q.ns,u,div_pow,← add_div]
    rw [div_eq_iff (by positivity),one_mul,hr,en,Fin.sum_univ_three]
  refine ⟨⟨u,normSq_iff _ h⟩,r,hr,fun w => ?_⟩
  simp [u,gen,Q.i,Q.j,Q.k,Fin.sum_univ_three]
  field_simp
  ring

theorem mix_contraction (h : UnitH e f) (l : UnitH d f) (ne : e≠d)
    (x : Config E) (v : Ax → ℝ) :
    en (fun a => ∑ b, v b * T d b (T e a f) x) ≤ en v := by
  by_cases hv : 0 < en v
  · obtain ⟨q,t,ht,hw⟩ := normalized v hv
    have eq (a : Ax) : ∑ b, v b * T d b (T e a f) x =
        t * T e a f (move d q x) := by
      obtain ⟨w,wq⟩ := (l.harm.other ne a) x
      rw [wq q,← hw]
      exact sum_congr rfl fun b _ => congrArg (v b * ·) (wq (basisG b))
    unfold en
    simp only [eq,mul_pow,← mul_sum,unit_frame h,ht]
    exact mul_le_of_le_one_right hv.le (by linarith [sq_nonneg (f (move d q x))])
  have zero (b : Ax) : v b = 0 := by
    have a : v b ^ 2 ≤ en v := single_le_sum (f:=fun i => v i^2)
      (fun _ _ => sq_nonneg _) (mem_univ _)
    nlinarith
  simp [en,zero]
theorem mix_bound (h : UnitH e f) (l : UnitH d f) (ne : e≠d)
    (x : Config E) (u v : Ax → ℝ) :
    -(∑ a, ∑ b, u a * v b * T d b (T e a f) x) ≤ (en u + en v)/2 := by
  have H := mix_contraction h l ne x v
  let W := fun a => ∑ b, v b * T d b (T e a f) x
  have k : (∑ a, ∑ b, u a * v b * T d b (T e a f) x) = ∑ a, u a * W a := by
    simp only [W,mul_sum,mul_assoc]
  have pos : 0 ≤ ∑ a, (u a ^2 + W a ^2 + 2*(u a*W a)) := by
    apply sum_nonneg; intro i _; nlinarith [sq_nonneg (u i + W i)]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at pos
  rw [k]
  change en W ≤ en v at H
  unfold en at *
  linarith
end Slice.Lattice
