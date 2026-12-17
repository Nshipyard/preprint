import Laplace
import Laws
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Bridge from a positive-time Laplace measurement to the compact moment model. -/
open MeasureTheory Real Set Filter
noncomputable section
namespace Detection

theorem sampling {ν : Measure ℝ} (h : Spectrum ν) (hn : ∀ᵐ x ∂ν, 0 ≤ x)
    {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ.support = ν.support ∧
      Law (ρ.map (kernel τ)) 0 1 ∧
      ∀ k : ℕ, moment (ρ.map (kernel τ)) k = Ctime ν (t + k * τ) / Ctime ν t := by
  have hp := time_pos h ht
  let f (x : ℝ) := ENNReal.ofReal (kernel t x / Ctime ν t)
  have hf : Measurable f := by unfold f kernel; fun_prop
  have hpos (x) : 0 < kernel t x / Ctime ν t := div_pos (exp_pos _) hp
  let ρ := ν.withDensity f
  have hi (g : ℝ → ℝ) :
      (∫ x, g x ∂ρ) = (∫ x, kernel t x * g x ∂ν) / Ctime ν t := by
    unfold ρ
    rw [integral_withDensity_eq_integral_toReal_smul hf
      (show ∀ᵐ x ∂ν, f x < ⊤ from Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    unfold f
    rw [ENNReal.toReal_ofReal (hpos x).le,smul_eq_mul]
    ring
  have hprob : IsProbabilityMeasure ρ := by
    have H := hi (fun _ => 1)
    simp only [integral_const,smul_eq_mul,mul_one] at H
    change ρ.real univ = Ctime ν t / Ctime ν t at H
    rw [div_self hp.ne'] at H
    constructor
    unfold Measure.real at H
    have hfin : ρ univ ≠ ⊤ := by intro hh; simp [hh] at H
    rw [← ENNReal.ofReal_toReal hfin,H,ENNReal.ofReal_one]
  have hs : ρ.support = ν.support := by
    have hw : {x | f x ≠ 0} = univ := eq_univ_of_forall fun x => (ENNReal.ofReal_pos.mpr (hpos x)).ne'
    ext x
    simp only [Measure.mem_support_iff_forall, pos_iff_ne_zero,ne_eq,ρ,withDensity_apply_eq_zero hf,hw,univ_inter]
  have hm : Measurable (kernel τ) := by unfold kernel; fun_prop
  refine ⟨ρ,hprob,hs,⟨Measure.isProbabilityMeasure_map hm.aemeasurable,?_⟩,?_⟩
  · apply (ae_map_iff (p := fun x => x ∈ Icc (0:ℝ) 1) hm.aemeasurable measurableSet_Icc).mpr
    apply (withDensity_absolutelyContinuous ν f).ae_le
    filter_upwards [hn] with x hx
    exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx)⟩
  · intro k
    unfold moment
    rw [integral_map hm.aemeasurable (by fun_prop),hi]
    congr 1
    unfold Ctime
    apply integral_congr_ae
    filter_upwards with x
    unfold kernel
    rw [← exp_nat_mul,← exp_add]
    congr 1
    ring

theorem energy_cut {τ E r : ℝ} (hτ : 0 < τ) (hr : 0 < r) :
    r < kernel τ E ↔ E < -log r / τ := by
  rw [kernel,← log_lt_log_iff hr (exp_pos _),log_exp, lt_div_iff₀ hτ]
  constructor <;> intro hh <;> linarith

#print axioms sampling
#print axioms energy_cut
end Detection
