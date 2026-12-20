import Positive
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Continuous
noncomputable section
namespace Slice.Lattice
open Set
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
theorem denomPos {b : ℝ} (hb : 0 ≤ b) : 0 < denom b := by unfold denom;positivity
theorem productFloor (T L : ℕ) (b h : ℝ) (hb : 0 ≤ b) :
    2*(L+4:ℝ)^3*h^2 ≤ denom b * (ratio T L b h - 1) := by
  have p : 1 ≤ moment T L b h := floorMG ..
  have q : 1 ≤ moment T L b (-h) := floorMG ..
  have u : h^2 * energyV b (Ymag T L) ≤ 4*(ratio T L b h-1) := by
    apply (upperMG b h (Ymag T L)).trans
    rw [cancelMean]
    change 4*(moment T L b h + moment T L b (-h)-2) ≤ _
    nlinarith [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q)]
  linarith [mul_le_mul_of_nonneg_left u (denomPos hb).le,
    mul_le_mul_of_nonneg_right (magneticLower T L b hb) (sq_nonneg h)]

theorem convexMG {n : Fin 4 → ℕ} [∀ i, NeZero (n i)] (b : ℝ) (f : W n) :
    ConvexOn ℝ univ (fun h => mg b h f) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a c ha hc sum
  have z : 0 < law n b 1 := partition _ _
  have u : law n b (tilt b (a*x+c*y) f) ≤ law n b (a • tilt b x f + c • tilt b y f) := by
    apply monotoneAvg
    apply ContinuousMap.le_def.mpr
    intro t
    have r := convexOn_exp.2 (mem_univ (x*cen b f t)) (mem_univ (y*cen b f t)) ha hc sum
    simp only [smul_eq_mul] at r
    simp only [tilt,weight,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      ContinuousMap.coe_mk,smul_eq_mul,add_mul,mul_assoc]
    exact r
  simp only [map_add,map_smul,smul_eq_mul] at u
  simp only [mg,smul_eq_mul,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right u z.le

theorem ratioCont (T L : ℕ) (b : ℝ) : Continuous (ratio T L b) := by
  have c : Continuous (moment T L b) := by
    change Continuous (fun h => mg b h (Ymag T L))
    simpa only [interior_univ,continuousOn_univ] using (convexMG b (Ymag T L)).continuousOn_interior
  simp_rw [show ratio T L b = fun h => moment T L b h * moment T L b (-h) from
    funext (cancelMean T L b)]
  exact c.mul (c.comp continuous_neg)
theorem mgZero {n : Fin 4 → ℕ} [∀ i, NeZero (n i)] (b : ℝ) (f : W n) : mg b 0 f = 1 := by
  have h : tilt b 0 f = 1 := by ext; simp [tilt,weight]
  rw [mg,h,div_self (show 0 < law n b 1 from partition _ _).ne']
theorem ratioZero (T L : ℕ) (b : ℝ) : ratio T L b 0 = 1 := by
  simp only [cancelMean,neg_zero,moment,mgZero,mul_one]
end Slice.Lattice
