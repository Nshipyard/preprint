import Response
noncomputable section
namespace Slice.Lattice
open MeasureTheory
set_option maxHeartbeats 1200000
variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]
theorem expTangent (t : ℝ) : Real.exp t - 1 ≤ t * Real.exp t := by
  have u := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at u
  linarith

def tilt (b h : ℝ) (f : W n) := weight (h • cen b f)
def mg (b h : ℝ) (f : W n) := law n b (tilt b h f) / law n b 1
theorem centerLaw (b : ℝ) (f : W n) : law n b (cen b f) = 0 := by
  have z : 0 < law n b 1 := partition _ _
  simp only [cen,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ z.ne',sub_self]
theorem floorMG (b h : ℝ) (f : W n) : 1 ≤ mg b h f := by
  have z : 0 < law n b 1 := partition _ _
  have u : law n b (h • cen b f + 1) ≤ law n b (tilt b h f) := by
    apply monotoneAvg
    intro x
    exact Real.add_one_le_exp _
  rw [map_add,map_smul,centerLaw,smul_zero,zero_add] at u
  exact (le_div_iff₀ z).mpr (by rw [one_mul];exact u)
theorem tiltSquare (b h : ℝ) (f : W n) :
    tilt b h f * tilt b h f = tilt b (2*h) f := by
  ext x
  simp only [tilt,weight,ContinuousMap.mul_apply,ContinuousMap.coe_mk,
    ContinuousMap.smul_apply,smul_eq_mul,← Real.exp_add]
  congr 1
  ring
theorem pairGap (b h : ℝ) (f : W n) :
    law n b (tilt b h f) - law n b 1 ≤ law n b ((h • cen b f) * tilt b h f) := by
  rw [← map_sub]
  apply monotoneAvg
  intro x
  exact expTangent _

theorem momentTest (b h : ℝ) (f : W n) :
    (mg b h f - 1)^2 ≤ h^2 * energyV b f * (mg b (2*h) f - (mg b h f)^2) := by
  have z : 0 < law n b 1 := partition _ _
  let g := tilt b h f
  let u := h • cen b f
  have a : law n b g - law n b 1 ≤ law n b (u * cen b g) := by
    have e : law n b u = 0 := by simp [u,centerLaw]
    rw [cen,mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,e,smul_zero,sub_zero]
    exact pairGap b h f
  have pos : 0 ≤ law n b g - law n b 1 := by
    have r := (le_div_iff₀ z).mp (floorMG b h f)
    rw [one_mul] at r
    exact sub_nonneg.mpr r
  have q := (pow_le_pow_left₀ pos a 2).trans (squareCS (law n b) (monotoneAvg _ _) u (cen b g))
  have v : mg b (2*h) f - (mg b h f)^2 = energyV b g := by
    rw [expandV]
    simp only [g,tiltSquare,mg]
  have r : law n b (u*u) = h^2 * law n b (cen b f * cen b f) := by
    simp only [u,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]
    ring
  rw [r] at q
  rw [v,energyV,energyV]
  change (law n b g / law n b 1 - 1)^2 ≤ _
  field_simp
  linarith
end Slice.Lattice
