import Mathlib.Tactic.LinearCombination
import Gaussian
import Dyadic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace Detection

def stretch (c t : ℝ) := t ^ (-5:ℤ) * exp (-c*√t)

theorem stretch_pos (c : ℝ) {t : ℝ} (ht : 0 < t) : 0 < stretch c t := by
  unfold stretch; positivity

theorem stretch_slope (c : ℝ) {t : ℝ} (ht : 0 < t) :
    slope (stretch c) t = 5 + c*(√2-1)/log 2 * √t := by
  have h2 : 0 < 2*t := by positivity
  unfold slope
  rw [log_div (stretch_pos _ ht).ne' (stretch_pos _ h2).ne']
  unfold stretch
  rw [log_mul (by positivity) (exp_pos _).ne',log_mul (by positivity) (exp_pos _).ne',
    log_exp,log_exp,log_zpow,log_zpow,log_mul (by norm_num) ht.ne',sqrt_mul (by norm_num)]
  push_cast
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  field_simp
  ring

theorem stretch_mass (c : ℝ) : Tendsto (mass (stretch c)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => (5 * log 2)/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun t : ℝ => c*(√2-1)/√t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h := h1.add h2
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [mass,stretch_slope c ht]
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hs := sqrt_pos.mpr ht
  field_simp
  nlinarith [congrArg (fun z => z*(c*(√2-1))) (sq_sqrt ht.le)]

theorem stretch_diverges {c : ℝ} (hc : 0 < c) :
    Tendsto (slope (stretch c)) atTop atTop ∧ Tendsto (lossK (stretch c)) atTop atTop := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hs := sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hu : 1 < √2 := by nlinarith [sqrt_nonneg 2]
  have hv : √2 < 2 := by nlinarith
  have hk : 0 < c*(√2-1)/log 2 := by exact div_pos (mul_pos hc (sub_pos.mpr hu)) hl
  constructor
  · apply (tendsto_atTop_add_const_left atTop 5 (Real.tendsto_sqrt_atTop.const_mul_atTop hk)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (stretch_slope c ht).symm
  · apply (tendsto_atTop_add_const_left atTop 5 (Real.tendsto_sqrt_atTop.const_mul_atTop (mul_pos hk (sub_pos.mpr hv)))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [lossK,stretch_slope c ht,stretch_slope c (show 0 < 2*t by positivity),
      sqrt_mul (by norm_num : (0:ℝ)≤2)]
    ring

def shifted (c d t : ℝ) := exp (-d*t)*stretch c t
theorem shifted_mass (c d : ℝ) : Tendsto (mass (shifted c d)) atTop (𝓝 d) := by
  have h := (stretch_mass c).add_const d
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold mass shifted
  rw [shift_slope _ _ (stretch_pos _ ht) (stretch_pos _ (by positivity))]
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  field_simp

theorem shifted_loss (c d : ℝ) {t : ℝ} (ht : 0 < t) :
    lossK (shifted c d) t = lossK (stretch c) t :=
  shift_loss _ _ (stretch_pos _ ht) (stretch_pos _ (by positivity)) (stretch_pos _ (by positivity))

theorem power_loss (d : ℝ) {t : ℝ} (ht : 0 < t) : lossK (shifted 0 d) t = 5 := by
  rw [shifted_loss _ _ ht,lossK,stretch_slope _ ht,stretch_slope _ (show 0 < 2*t by positivity)]
  ring

/-- The pushforward of the two positive densities by addition, with a fixed shift. -/
theorem physical_example {c : ℝ} (hc : 0 < c) (d : ℝ) :
    ∃ ν : Measure ℝ, Spectrum ν ∧ edge ν = d ∧ ∀ t > 0, Ctime ν t = shifted c d t := by
  let m : Measure ℝ := volume.restrict (Ioi 0)
  let w := fun z : ℝ × ℝ => 1/24 * z.1^4 * (c/(2*√π) * z.2^((-3:ℝ)/2) *
    exp (-(c^2)/(4*z.2)))
  let W := fun z => ENNReal.ofReal (w z)
  let F := fun z : ℝ × ℝ => z.1+z.2+d
  let ρ := (m.prod m).withDensity W
  let ν := ρ.map F
  have hF : Measurable F := by unfold F; fun_prop
  have hw : Measurable W := by unfold W w; fun_prop
  have hp : ∀ᵐ z ∂m.prod m, 0 < z.1 ∧ 0 < z.2 := by
    rw [Measure.ae_prod_iff_ae_ae (by measurability)]
    have hi : ∀ᵐ x ∂m, 0 < x := ae_restrict_mem measurableSet_Ioi
    exact hi.mono fun _ hx => hi.mono fun _ hy => ⟨hx,hy⟩
  have hb : ∀ᵐ y ∂ν, y ∈ Ici d := by
    apply (ae_map_iff (p := fun y => y ∈ Ici d) hF.aemeasurable measurableSet_Ici).mpr
    apply (withDensity_absolutelyContinuous (m.prod m) W).ae_le
    filter_upwards [hp] with z hz
    change d ≤ z.1+z.2+d
    linarith [hz.1,hz.2]
  have eq (t : ℝ) (ht : 0 < t) : Ctime ν t = shifted c d t := by
    have hf : AEStronglyMeasurable (kernel t) ν := by unfold kernel; fun_prop
    unfold Ctime ν
    rw [integral_map hF.aemeasurable hf]
    unfold ρ
    rw [integral_withDensity_eq_integral_toReal_smul hw
      (show ∀ᵐ z ∂m.prod m, W z < ⊤ from Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    unfold shifted stretch
    rw [← power_transform ht,← levy_transform hc ht,mul_mul_mul_comm (1/24:ℝ) _ (c/(2*√π)) _,
      ← integral_prod_mul,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hp] with z hz
    have hz2 := hz.2
    have hn : 0 ≤ w z := by unfold w; positivity
    dsimp only [W,kernel,F]
    rw [ENNReal.toReal_ofReal hn, smul_eq_mul]
    unfold w
    have h : exp (-(c^2)/(4*z.2))*exp (-t*(z.1+z.2+d)) =
        exp (-d*t)*exp (-t*z.1)*exp (-(c^2)/(4*z.2)-t*z.2) := by
      rw [← exp_add,← exp_add,← exp_add];congr 1;ring
    linear_combination (1/24*z.1^4*(c/(2*√π)*z.2^((-3:ℝ)/2))) * h
  have hpos (t : ℝ) (ht : 0 < t) : 0 < Ctime ν t := by
    rw [eq t ht]
    exact mul_pos (exp_pos _) (stretch_pos _ ht)
  have hspec : Spectrum ν := by
    refine ⟨?_,⟨d,Measure.support_subset_of_isClosed isClosed_Ici hb⟩,?_⟩
    · intro hn
      have HH := hpos 1 one_pos
      simp [Ctime,hn] at HH
    · intro t ht
      by_contra hh
      exact (hpos t ht).ne' (integral_undef hh)
  refine ⟨ν, hspec, tendsto_nhds_unique (mass_limit hspec) ((shifted_mass c d).congr' ?_), eq⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [mass,slope,eq t ht,eq (2*t) (by positivity)]
#print axioms physical_example
#print axioms stretch_diverges
#print axioms shifted_loss
#print axioms power_loss
end Detection
