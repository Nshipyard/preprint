import Outer
noncomputable section
namespace Slice.Lattice
open scoped Classical
open Finset MeasureTheory Quaternion
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
variable {E P : Type}
variable {s : E → Finset P} {z f : P → Fn E} {S : Finset E} {β : ℝ}
variable {B : Finset P} {c : P → ℝ} [Fintype P]
theorem sumBudget (l : Layout s B S) (hc : OnSet c B) :
    ∑ e ∈ S, budget s c B e = 4*mass c := by
  unfold budget mass
  rw [exchange,mul_sum]
  apply Eq.trans _ (sum_subset (subset_univ B) (f:=fun p => 4*c p^2)
    (fun p _ hp => by rw [hc _ hp];ring))
  exact sum_congr rfl fun p hp => by rw [l.four p hp];norm_num

variable [Fintype E]
theorem combined (l : Layout s B S) (w : Words s z) (hc : OnSet c B) (hb : 0 ≤ β)
    (m : ℝ) (copy : mass c = 2*m) :
    8*m/((4+6*β)*(44+83*β)) ≤ reading (base E) (∑ p, pot β z p) (∑ p, scale c z p) ∧
    8*m/((7/2+6*β)*(143/4+82*β)) ≤ reading (base E) (∑ p, pot β z p) (∑ p, scale c z p) := by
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
  have q : (L J.energy)^2 ≤ L (F*F) * ((84*N - 3*L J.energy)+(2+19*β)*L J.energy) :=
    J.estimate (base E) stable D.first _ _ a force
  have dn : 0 ≤ L (F*F) := by
    rw [← L.map_zero]
    exact mon (fun x => mul_self_nonneg (F x))
  apply loss _ _ _ _ _ hb (partition _ _)
  rw [← copy]
  apply sharpen _ _ _ _ hb dn h
  convert q using 2
  ring
end Slice.Lattice
