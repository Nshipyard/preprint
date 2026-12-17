import Endpoints

/-! The limiting obstruction survives removal of both endpoint atoms. -/
open MeasureTheory Set
noncomputable section
namespace Detection

theorem contact {N : ℕ} {r s ε : ℝ} (hN : 0 < N) (hr : 0 < r)
    (hrs : r < s) (hs : s < 1) (hε : 0 < ε) :
    ∃ a > (0:ℝ), ∃ μ ν : Measure ℝ, Law μ a r ∧ Law ν a 1 ∧ ApproachesOne ν ∧
      2/(1+(detector 0 r N).eval s) ≤ ν.real (Icc s 1) ∧
      ∀ k ≤ N, |moment μ k - moment ν k| < ε := by
  let h := 2/(1+(detector 0 r N).eval s)
  have hd := detector_gt hN hr hrs
  have hp : 0 < 1+(detector 0 r N).eval s := by linarith
  have h0 : 0 < h := div_pos (by norm_num) hp
  have h1 : h < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  obtain ⟨u,hu,hub⟩ := exists_between (lt_min h0 hε)
  have hu' := (lt_min_iff.mp hub).1
  have hv : 0 < 1-u := by linarith
  have hi : (h-u)/(1-u) < h := (div_lt_iff₀ hv).mpr (by nlinarith)
  obtain ⟨a,ha,μ,ν,hμ,hν,hg,hb,hm⟩ := avoid_zero hN hr hrs hs
    (div_pos (sub_pos.mpr hu') hv) hi
  obtain ⟨ρ,hρ,hg'⟩ := diffuse hs
  letI := hρ.1
  letI := hν.1
  letI := hμ.1
  obtain ⟨x,hx⟩ := hμ.2.exists
  have har : a ≤ r := hx.1.trans hx.2
  have hw : Law ρ a 1 := ⟨hρ.1,hρ.2.mono fun _ hx => ⟨har.trans (hrs.le.trans hx.1),hx.2⟩⟩
  refine ⟨a,ha,μ,_,hμ,mix_law hw hν hu.le hv.le (by ring),⟨?_,?_⟩,?_,?_⟩
  · exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure hg'.1 _,Measure.ae_smul_measure hg.1 _⟩
  · intro b hbt
    simp only [mix,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hu).ne' (hg'.2 b hbt).ne') le_self_add
  · rw [← integral_indicator_one measurableSet_Icc, mix_int (f := (Icc s 1).indicator (1 : ℝ → ℝ)) hu.le hv.le
      ((integrable_const (1:ℝ)).indicator measurableSet_Icc)
      ((integrable_const (1:ℝ)).indicator measurableSet_Icc)]
    have H : (∫ x, (Icc s 1).indicator (1 : ℝ → ℝ) x ∂ρ) = 1 := by
      calc
        _ = ∫ _ : ℝ, (1:ℝ) ∂ρ := integral_congr_ae (hρ.2.mono fun _ hx => indicator_of_mem hx _)
        _ = _ := by simp
    rw [H,integral_indicator_one measurableSet_Icc]
    change h ≤ _
    linarith [(div_le_iff₀ hv).mp hb]
  · intro k hk
    have bounds {σ : Measure ℝ} (H : Law σ a 1) : 0 ≤ moment σ k ∧ moment σ k ≤ 1 := by
      refine ⟨integral_nonneg_of_ae (H.2.mono fun _ hx => pow_nonneg (ha.le.trans hx.1) _),?_⟩
      simpa using moment_le_endpoint ha.le H k
    rw [hm k hk,show moment (mix u (1-u) ρ ν) k = u*moment ρ k+(1-u)*moment ν k from
      mix_int (f := fun x : ℝ => x^k) hu.le hv.le (law_integral hw (by fun_prop))
        (law_integral hν (by fun_prop))]
    have he := (lt_min_iff.mp hub).2
    rw [abs_lt]
    obtain ⟨a₁,a₂⟩ := bounds hw
    obtain ⟨b₁,b₂⟩ := bounds hν
    constructor <;> nlinarith
#print axioms contact
end Detection
