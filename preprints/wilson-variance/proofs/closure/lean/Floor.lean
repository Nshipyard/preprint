import Inner
noncomputable section
namespace Slice.Lattice
open scoped Classical
open Finset MeasureTheory Quaternion
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
variable {E P : Type}
variable {s : E → Finset P} {z f : P → Fn E} {S : Finset E} {β : ℝ}
variable {B : Finset P} {c : P → ℝ} {e : E} {o : P → E}
def budget (s : E → Finset P) (c : P → ℝ) (B : Finset P) (e : E) :=
   ∑ p ∈ patch s B e, c p ^ 2
theorem separated (h : Matching s e B o) (f : P → Fn E) (x : Config E) :
    (∑ d ∈ opposite s e B o, ∑ j ∈ opposite s e B o, crossSq s f x d j) = 0 := by
  apply sum_eq_zero
  intro d hd
  apply sum_eq_zero
  intro j hj
  unfold crossSq
  split
  · rfl
  next n => simp [mix,T,both,h.split d hd j hj n]
variable [Fintype P] [Fintype E]
def av (z : P → Fn E) (β : ℝ) := avg (base E) (∑ p, pot β z p)
theorem locFloor (h : Matching s e B o) (w : Words s z) (b : 0 ≤ β) (c : P → ℝ) :
    2*budget s c B e * av z β 1 ≤ (7/2+6*β) *
      ∑ a, av z β (grad s (scale c z) e a * grad s (scale c z) e a) := by
  let S := opposite s e B o
  let D := w.aff (fun _ => β) S
  let J := fun a => jf (sub_aff w h c a) D
  let N := budget s c B e
  let L := av z β
  have mon : Monotone L := monotoneAvg _ _
  have he : 8*(N/4*L 1) ≤ ∑ a, L (J a).energy := by
    have lo : (2*N) • (1 : Fn E) ≤ ∑ a, (J a).energy := by
      apply ContinuousMap.le_def.mpr
      intro x
      simp only [ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,
        mul_one,ContinuousMap.sum_apply,J,energyView,chunkEnergy h w,N,budget,mul_sum]
      exact sum_le_sum fun p _ => by nlinarith [mul_nonneg (sq_nonneg (c p)) (sq_nonneg (z p x))]
    have t := mon lo
    rw [map_smul,smul_eq_mul,map_sum] at t
    linarith
  have hd : (∑ a, (L (J a).diagonal + L (J a).mixedSq)) ≤ 12*(N/4*L 1) := by
    have up : (∑ a, ((J a).diagonal+(J a).mixedSq)) ≤ (3*N) • (1 : Fn E) := by
      apply ContinuousMap.le_def.mpr
      intro x
      simp only [ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,
        mul_one,ContinuousMap.sum_apply,ContinuousMap.add_apply,J,diagView,mixedView,
        separated h,add_zero,chunkDiagonal h w,N,budget,mul_sum]
      exact sum_le_sum fun p _ => by nlinarith [mul_nonneg (sq_nonneg (c p)) (sq_nonneg (z p x))]
    have t := mon up
    simp only [map_sum,map_add,map_smul,smul_eq_mul] at t
    linarith
  have hc : (∑ a, L (J a).curvature) ≤ 6*β * ∑ a, L (J a).energy := by
    rw [mul_sum]
    exact sum_le_sum fun a _ => curve_integral w b (sub_aff w h c a) D h.cap
  have r := Slice.inner (base E) J β (N/4*L 1) (fun _ => stable)
    (fun _ => D.first) he hd hc b
  simp only [chunkSum] at r
  convert r using 1
  unfold N; ring
  rfl
end Slice.Lattice
