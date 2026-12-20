import Tilt
noncomputable section
namespace Slice.Lattice
open MeasureTheory
set_option maxHeartbeats 1200000
variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]
theorem halfExp (x : ℝ) (hx : 0 ≤ x) :
    x^2 ≤ 4 * (Real.exp x + Real.exp (-x) - 2) := by
  have a := pow_le_pow_left₀ (show 0 ≤ x/2+1 by positivity) (Real.add_one_le_exp (x/2)) 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at a
  linarith [Real.add_one_le_exp (-x)]
theorem bothExp (x : ℝ) : x^2 ≤ 4 * (Real.exp x + Real.exp (-x) - 2) := by
  rcases le_total 0 x with u|u
  · exact halfExp x u
  have t := halfExp (-x) (neg_nonneg.mpr u)
  rw [neg_neg] at t
  linarith

theorem upperMG (b h : ℝ) (f : W n) :
    h^2 * energyV b f ≤ 4 * (mg b h f + mg b (-h) f - 2) := by
  have z : 0 < law n b 1 := partition _ _
  have a : law n b ((h^2) • (cen b f * cen b f)) ≤
      law n b ((4:ℝ) • (tilt b h f + tilt b (-h) f - (2:ℝ) • 1)) := by
    apply monotoneAvg
    apply ContinuousMap.le_def.mpr
    intro x
    simp only [tilt,weight,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
      ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,
      ContinuousMap.coe_mk,smul_eq_mul,neg_mul,mul_one]
    linarith [bothExp (h*cen b f x)]
  simp only [map_smul,map_sub,map_add,smul_eq_mul] at a
  unfold energyV mg
  field_simp
  linarith

theorem lowerMG (b h d K : ℝ) (f : W n) (hd : 0 < d)
    (gap : 1+d ≤ mg b h f) (budget : mg b (2*h) f - (mg b h f)^2 ≤ K) :
    d^2 ≤ h^2 * energyV b f * K := by
  have u : 0 ≤ energyV b f := by
    apply div_nonneg _ (partition _ _).le
    rw [← (law n b).map_zero]
    exact monotoneAvg _ _ (fun x => mul_self_nonneg (cen b f x))
  exact (pow_le_pow_left₀ hd.le (show d ≤ mg b h f - 1 by linarith) 2).trans
    ((momentTest b h f).trans (mul_le_mul_of_nonneg_left budget (by positivity)))
end Slice.Lattice
