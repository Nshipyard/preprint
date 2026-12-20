import Limit
noncomputable section
namespace Slice.Lattice
open scoped Classical
open Finset MeasureTheory Quaternion
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
variable {E P : Type}
variable {s : E → Finset P} {z f : P → Fn E} {S : Finset E} {β : ℝ}
variable {B : Finset P} {c : P → ℝ} [Fintype P]
variable [Fintype E]
theorem exteriorEstimate (l : Layout s B S) (w : Words s z) (hc : OnSet c B) (hb : 0 ≤ β)
    (A : Fn E) (outside : ∀ e ∈ S, Flat e (A - ∑ p,scale c z p)) :
    8*(mass c * av z β 1) ≤ (7/2+6*β)*(143/4+82*β)*av z β (A*A) := by
  let L := av z β
  let H := w.aff c S
  let D := w.aff (fun _ => β) S
  let J := jf H D
  let F := ∑ p, scale c z p
  let N := mass c * L 1
  have mon : Monotone L := monotoneAvg _ _
  have h : 8*N ≤ (7/2+6*β)*L J.energy := by
    have k (e : E) (he : e ∈ S) := locFloor (l.matching e he).choose_spec w hb c
    have u := sum_le_sum k
    rw [← sum_mul,← mul_sum,sumBudget l hc,← mul_sum] at u
    have eq : L J.energy = ∑ e ∈ S, ∑ a, av z β (grad s (scale c z) e a * grad s (scale c z) e a) := by
      have point : J.energy = ∑ e ∈ S, ∑ a, grad s (scale c z) e a * grad s (scale c z) e a := by
        ext x
        rw [energyView]
        simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,speed,en,sq]
      rw [point]
      simp only [map_sum]
      rfl
    rw [eq]
    unfold N L
    linarith
  have a : L J.diagonal + L J.mixedSq ≤ 84*N - 3*L J.energy := by
    have pt : J.diagonal + J.mixedSq + (3:ℝ) • J.energy ≤ (84*mass c) • (1 : Fn E) := by
      apply ContinuousMap.le_def.mpr
      intro x
      simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
        smul_eq_mul,mul_one,J,diagView,mixedView,energyView]
      rw [show 84*mass c=21*(∑ e ∈ S,budget s c B e) by rw [sumBudget l hc]; ring,
        mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
      refine sum_le_sum fun e he => ?_
      linarith [part_bound w hc x e (l.load e he),row_bound w l hc x e he]
    have t := mon pt
    rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at t
    unfold N
    linarith
  have force := curve_integral w hb H D l.cap
  have dn : 0 ≤ L (A*A) := by
    rw [← L.map_zero]
    exact mon (fun x => mul_self_nonneg (A x))
  have gradA (i : Dir S) : Along (direction i) A (J.g i) := by
    have d := (outside _ i.1.property).der i.2
    have g : Along (direction i) F (J.g i) := J.first i
    intro t x
    have u := (d t x).add (g t x)
    change HasDerivAt (fun r => (A-F) ((direction i).rot r x) + F ((direction i).rot r x))
      ((0 : Fn E) ((direction i).rot t x) + J.g i ((direction i).rot t x)) t at u
    simpa only [ContinuousMap.sub_apply,sub_add_cancel,ContinuousMap.zero_apply,zero_add] using u
  have q := squareCS L mon A J.Y
  have test : L (A * J.Y) = L J.energy := J.test (base E) stable D.first A _ gradA
  have id : L (J.Y*J.Y) = 2 * L J.energy + L J.diagonal + L J.curvature + L J.mixedSq :=
    J.identity (base E) stable D.first
  rw [test,id] at q
  apply sharpen _ _ _ _ hb dn h
  apply q.trans
  apply mul_le_mul_of_nonneg_left _ dn
  change L J.curvature ≤ 19*β*L J.energy at force
  linarith
end Slice.Lattice
