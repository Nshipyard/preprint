import Geometry
noncomputable section
namespace Slice
open MeasureTheory Finset
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable {I K P E A : Type} [Fintype I] [Fintype K] [Fintype P] [Fintype E] [Fintype A]
variable {r : I → Flow Ω} {V f : Obs Ω} {B : I → Obs Ω}
variable {R : I → K → Flow Ω} {U : I → K → Obs Ω}

def mass (c : P → ℝ) := ∑ p, c p^2
set_option maxHeartbeats 600000 in
theorem certificate (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Jet r V B f) (T : ∀ i, Jet (R i) V (U i) (J.g i))
    (inv : ∀ i, Invariant μ (r i)) (v : ∀ i, Along (r i) V (B i))
    (inv' : ∀ i k, Invariant μ (R i k)) (v' : ∀ i k, Along (R i k) V (U i k))
    (b m : ℝ) (hb : 0 ≤ b) (c : P → ℝ) (copy : mass c = 2*m)
    (z y : P → Ω → ℝ) (unit : ∀ p x, z p x ^ 2 + y p x ^ 2 = 1)
    (ie : ∀ x, (∑ i, (T i).energy x) = ∑ p, 4*c p^2*(2+z p x^2))
    (idg : ∀ x, (∑ i, ((T i).diagonal x+(T i).mixedSq x)) = ∑ p, 12*c p^2*(1-z p x^2))
    (mx : ∀ x, J.mixedSq x = ∑ p, 12*c p^2*(2+z p x^2))
    (ic : ∀ x, ActionRows A E b 6 (∑ i, (T i).energy x) (∑ i, (T i).curvature x))
    (ac : ∀ x, ActionRows A E b 19 (J.energy x) (J.curvature x))
    (al : ∀ x, Alignment P E c (J.energy x) (J.diagonal x)) :
    8*m/((4+6*b)*(44+83*b)) ≤ reading μ V f ∧
    8*m/((7/2+6*b)*(143/4+82*b)) ≤ reading μ V f := by
  apply loss μ V f b m hb (partition μ V)
  rw [← copy]
  apply raw μ J T inv v inv' v' b _ hb
  · have h : (8*mass c) • (1 : Obs Ω) ≤ ∑ i, (T i).energy := by
      apply ContinuousMap.le_def.mpr
      intro x
      simp only [ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,
        mul_one,ContinuousMap.sum_apply,ie,mass,mul_sum]
      apply sum_le_sum
      intro p _
      nlinarith only [mul_nonneg (sq_nonneg (c p)) (sq_nonneg (z p x))]
    have t := monotoneAvg μ V h
    rw [map_smul,smul_eq_mul,map_sum,mul_assoc] at t
    exact t
  · have h : (∑ i, ((T i).diagonal+(T i).mixedSq)) ≤ (12*mass c) • (1 : Obs Ω) := by
      apply ContinuousMap.le_def.mpr
      intro x
      simp only [ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,
        mul_one,ContinuousMap.sum_apply,ContinuousMap.add_apply,idg,mass,mul_sum]
      apply sum_le_sum
      intro p _
      nlinarith only [mul_nonneg (sq_nonneg (c p)) (sq_nonneg (z p x))]
    have t := monotoneAvg μ V h
    simp only [map_sum,map_add,map_smul,smul_eq_mul,mul_assoc] at t ⊢
    exact t
  · have h : (∑ i, (T i).curvature) ≤ (6*b) • ∑ i, (T i).energy := by
      apply ContinuousMap.le_def.mpr
      intro x
      simp only [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sum_apply]
      exact action (ic x) hb
    simpa only [map_sum,map_smul,smul_eq_mul] using monotoneAvg μ V h
  · have h : J.diagonal + J.mixedSq + (3:ℝ) • J.energy ≤ (84*mass c) • (1 : Obs Ω) := by
      apply ContinuousMap.le_def.mpr
      intro x
      simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
        ContinuousMap.one_apply,mul_one,mx,mass]
      have k : (∑ p, 12*c p^2*(2+z p x^2)) ≤ 36*∑ p, c p^2 := by
        rw [mul_sum]
        apply sum_le_sum
        intro p _
        have u : z p x^2 ≤ 1 := by linarith [unit p x,sq_nonneg (y p x)]
        nlinarith only [mul_le_mul_of_nonneg_left u (sq_nonneg (c p))]
      linarith [alignment (al x)]
    simpa only [map_add,map_smul,smul_eq_mul,mul_assoc] using monotoneAvg μ V h
  · have h : J.curvature ≤ (19*b) • J.energy := by
      apply ContinuousMap.le_def.mpr
      intro x
      exact action (ac x) hb
    simpa only [map_smul,smul_eq_mul] using monotoneAvg μ V h
end Slice
