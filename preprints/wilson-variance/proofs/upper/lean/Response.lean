import Target
noncomputable section
namespace Slice.Lattice
open Finset MeasureTheory
open scoped Classical
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 110000
variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]
def movedObs (c : Face n → ℝ) (k : ZMod (n 3)) : W n :=
  ⟨fun x => obs loopFace c (shiftField k x),
    (obs loopFace c).continuous.comp (continuous_pi (fun _ => continuous_apply _))⟩
theorem shiftLaw (k : ZMod (n 3)) (b : ℝ) (f g : W n)
    (e : ∀ x, g x = f (shiftField k x)) : law n b g = law n b f := by
  let h := shiftMeasure (n:=n) k
  let u := f * weight (density (loopFace (n:=n)) b)
  have r := integral_map (μ:=base (Bond n)) h.measurable.aemeasurable
    (u.continuous.aestronglyMeasurable)
  rw [h.map_eq] at r
  apply Eq.trans _ r.symm
  change (∫ x, (g * weight (density (loopFace (n:=n)) b)) x ∂base (Bond n)) = _
  simp only [u,ContinuousMap.mul_apply,weight,ContinuousMap.coe_mk,e,shiftDensity]

theorem sameCost (c : Face n → ℝ) (k : ZMod (n 3)) (b : ℝ) :
    energyV b (movedObs c k) = single b c := by
  unfold single
  rw [expandV,expandV,shiftLaw k b (obs loopFace c) (movedObs c k) (fun _ => rfl),
    shiftLaw k b (obs loopFace c * obs loopFace c) (movedObs c k * movedObs c k) (fun _ => rfl)]

theorem varianceSum {A : Type} [Fintype A] (b : ℝ) (f : A → W n) :
    energyV b (∑ i, f i) ≤ Fintype.card A * ∑ i, energyV b (f i) := by
  have q : cen b (∑ i, f i) = ∑ i, cen b (f i) := by
    simp only [cen,map_sum,sum_div,sum_smul,sum_sub_distrib]
  let g := fun i => cen b (f i)
  have u : law n b ((∑ i,g i)*(∑ i,g i)) ≤
      law n b ((Fintype.card A : ℝ) • (∑ i,g i * g i)) := by
    apply monotoneAvg
    apply ContinuousMap.le_def.mpr
    intro x
    simp only [ContinuousMap.mul_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    simpa only [card_univ,sq,one_mul,sum_const,nsmul_eq_mul,mul_one] using
      (sum_mul_sq_le_sq_mul_sq (univ : Finset A) (fun _ => (1:ℝ)) (fun i => g i x))
  rw [map_smul,map_sum,smul_eq_mul] at u
  unfold energyV
  rw [q,← sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right u (partition _ _).le

def response (b : ℝ) (c : Face n → ℝ) := energyV b (∑ k, movedObs c k)
theorem responseCost (b : ℝ) (c : Face n → ℝ) :
    response b c ≤ (n 3 : ℝ)^2 * single b c := by
  apply le_trans (varianceSum b (movedObs c))
  simp only [sameCost,sum_const,card_univ,nsmul_eq_mul,ZMod.card]
  exact le_of_eq (by ring)
theorem responseNecessary {C : ℝ} (h : AllUpper C)
    (size : ∀ i, 4 ≤ n i) (b : ℝ) (hb : 0 ≤ b)
    (c : Face n → ℝ) (hc : Supported c) :
    response b c ≤ (n 3 : ℝ)^2 * (C/(1+b)^2 * mass c) :=
  (responseCost b c).trans (mul_le_mul_of_nonneg_left
    (realTest _ _ (h n size b hb) c hc) (sq_nonneg _))
end Slice.Lattice
