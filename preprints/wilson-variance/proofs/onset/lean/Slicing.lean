import Exterior
noncomputable section
namespace Slice.Lattice
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]
theorem zeroLayer (c : Face n → ℝ) : movedObs c 0 = obs loopFace c := by
  have u (x : Config (Bond n)) : shiftField (n:=n) 0 x = x := by
    funext e
    simp [shiftField]
  ext x
  simp [movedObs,u]
theorem away (c : Face n → ℝ) (hc : Supported c)
    (e : Bond n) (he : e ∈ active n 0) (k : ZMod (n 3)) (hk : k≠0) :
    Flat e (movedObs c k) := by
  intro x q
  simp only [movedObs,ContinuousMap.coe_mk,obs,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,shiftFace]
  apply sum_congr rfl
  intro p _
  by_cases h : c p = 0
  · simp [h]
  have ht : (timeShift n k p).1 3 = k := by
    change p.1 3 + (Pi.single (3:Fin 4) k : Sites n) 3 = k
    simp [(hc p h).2]
  have miss : ∀ a, loopFace (timeShift n k p) a ≠ e := by
    intro a eq
    have m : Hit e (timeShift n k p) := ⟨orderFace a,eq⟩
    have v := (space_hit m (hc p h).1).2.2
    have z : e.1 3 = 0 := by simpa [chosen] using (act.mp he).2
    exact hk (ht.symm.trans (v.symm.trans z))
  exact congrArg (fun u : G => c p • u.val.re) (unchanged _ e miss x q)

theorem centeredAway (c : Face n → ℝ) (hc : Supported c) (b : ℝ)
    (e : Bond n) (he : e ∈ active n 0) :
    Flat e (cen b (∑ k,movedObs c k) - obs loopFace c) := by
  intro x q
  have u : ∑ k,movedObs c k =
      obs loopFace c + ∑ k ∈ univ.erase 0, movedObs c k := by
    rw [← zeroLayer,add_sum_erase _ _ (mem_univ _)]
  rw [u]
  simp only [cen,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,ContinuousMap.one_apply]
  have s : ∑ k ∈ univ.erase 0, movedObs c k (move e q x) =
      ∑ k ∈ univ.erase 0, movedObs c k x :=
    sum_congr rfl fun k hk => away c hc e he k (mem_erase.mp hk).1 x q
  rw [s]
  ring
end Slice.Lattice
