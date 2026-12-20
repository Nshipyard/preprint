import Checks
import Mathlib.MeasureTheory.Measure.Haar.Unique
noncomputable section
namespace Slice.Lattice
open Finset MeasureTheory
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 90000
variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]
def shiftField (k : ZMod (n 3)) : Config (Bond n) →* Config (Bond n) where
  toFun x e := x (e.1 + (Pi.single (3:Fin 4) k : Sites n), e.2)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem shiftMeasure (k : ZMod (n 3)) :
    MeasurePreserving (shiftField (n:=n) k) (base (Bond n)) (base (Bond n)) := by
  apply MonoidHom.measurePreserving _ _ rfl
  · exact continuous_pi (fun _ => continuous_apply _)
  intro y
  refine ⟨fun e => y (e.1 - (Pi.single (3:Fin 4) k : Sites n), e.2),?_⟩
  funext e
  simp [shiftField]

omit [∀ i, NeZero (n i)] in
theorem shiftFace (k : ZMod (n 3)) (p : Face n) (x : Config (Bond n)) :
    trace (loopFace p) (shiftField k x) = trace (loopFace (timeShift n k p)) x := by
  have t (a v : Sites n) (i : Fin 4) : step a i + v = step (a+v) i := by
    funext j
    simp only [Pi.add_apply,step]
    split <;> abel
  change (word _ _).val.re = (word _ _).val.re
  rw [boundary,boundary]
  simp only [shiftField,MonoidHom.coe_mk,OneHom.coe_mk,t]
  rfl

theorem shiftDensity (k : ZMod (n 3)) (b : ℝ) (x : Config (Bond n)) :
    density loopFace b (shiftField k x) = density loopFace b x := by
  simp only [density,ContinuousMap.smul_apply,ContinuousMap.sum_apply,shiftFace]
  rw [Equiv.sum_comp (timeShift n k) (fun p => trace (loopFace p) x)]

theorem equalMean (k : ZMod (n 3)) (b : ℝ) (p : Face n) :
    avg (base (Bond n)) (density loopFace b) (trace (loopFace (timeShift n k p))) =
    avg (base (Bond n)) (density loopFace b) (trace (loopFace p)) := by
  let f := trace (loopFace p) * weight (density loopFace b)
  have h := shiftMeasure (n:=n) k
  have r := integral_map (μ:=base (Bond n)) h.measurable.aemeasurable (f.continuous.aestronglyMeasurable)
  rw [h.map_eq] at r
  apply Eq.trans _ r.symm
  change (∫ x, (trace (loopFace (timeShift n k p)) * weight (density (loopFace (n:=n)) b) : Obs (Config (Bond n))) x
    ∂base (Bond n)) = _
  simp only [f,ContinuousMap.mul_apply,weight,ContinuousMap.coe_mk,shiftFace,shiftDensity]

theorem centered (c : Face n → ℝ) (k : ZMod (n 3)) (b : ℝ) :
    avg (base (Bond n)) (density loopFace b) (obs loopFace (delta c k)) = 0 := by
  let L := avg (base (Bond n)) (density loopFace b)
  have h := Equiv.sum_comp (timeShift n k) (fun p => c p * L (trace (loopFace p)))
  simp only [L,equalMean] at h
  simp only [obs,delta,map_sum,map_smul,smul_eq_mul,sub_mul,sum_sub_distrib,h,sub_self]

def meanDiff (c : Face n → ℂ) (k : ZMod (n 3)) (b : ℝ) : ℂ :=
  let L := avg (base (Bond n)) (density loopFace b)
  let r : Obs (Config (Bond n)) := ⟨fun x => (diff c k x).re, by unfold diff; fun_prop⟩
  let i : Obs (Config (Bond n)) := ⟨fun x => (diff c k x).im, by unfold diff; fun_prop⟩
  ((L r / L 1 : ℝ) : ℂ) + ((L i / L 1 : ℝ) : ℂ)*Complex.I

theorem meanZero (c : Face n → ℂ) (k : ZMod (n 3)) (b : ℝ) : meanDiff c k b = 0 := by
  have r : (⟨fun x => (diff c k x).re, by unfold diff; fun_prop⟩ : Obs (Config (Bond n))) =
      obs loopFace (delta (fun p => (c p).re) k) := by
    ext x
    simp [diff,Complex.re_sum,obs,delta,ContinuousMap.sum_apply]
  have i : (⟨fun x => (diff c k x).im, by unfold diff; fun_prop⟩ : Obs (Config (Bond n))) =
      obs loopFace (delta (fun p => (c p).im) k) := by
    ext x
    simp [diff,Complex.im_sum,obs,delta,ContinuousMap.sum_apply]
  simp [meanDiff,r,i,centered]

def variance (c : Face n → ℂ) (k : ZMod (n 3)) (b : ℝ) :=
  let L := avg (base (Bond n)) (density loopFace b)
  let f : Obs (Config (Bond n)) :=
    ⟨fun x => ‖diff c k x - meanDiff c k b‖^2, by unfold diff; fun_prop⟩
  L f / L 1

theorem halfVariance (c : Face n → ℂ) (k : ZMod (n 3)) (b : ℝ) :
    variance c k b / 2 = twoSlice c k b := by
  simp only [variance,meanZero,sub_zero,twoSlice,power]
  ring

theorem varianceWilson (size : ∀ i, 4 ≤ n i) (c : Face n → ℂ) (hc : SupportedC c)
    (k : ZMod (n 3)) (hk : k≠0) (b : ℝ) (hb : 0≤b) :
    8*cmass c/((7/2+6*b)*(143/4+82*b)) ≤ variance c k b / 2 := by
  rw [halfVariance]
  exact (complexWilson size c hc k hk b hb).2
end Slice.Lattice
