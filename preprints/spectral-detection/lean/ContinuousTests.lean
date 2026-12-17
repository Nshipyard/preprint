import Endpoints

/-! No finite menu of continuous measurements can compensate for a missing margin. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Detection

theorem continuous_tests {a r ε : ℝ} (har : a < r) (hr : r < 1)
    {B : Set (Measure ℝ)} (hB : ∀ ν ∈ B, Law ν a 1)
    (fails : ∀ s ∈ Ioo r 1, ∀ η : ℝ, 0 < η → ∃ ν ∈ B, ν.real (Icc s 1) < η)
    {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (hε : 0 < ε) :
    ∃ μ ν, Law μ a r ∧ ν ∈ B ∧ ∀ i, |(∫ x, f i x ∂ν) - ∫ x, f i x ∂μ| < ε := by
  let D (i : ι) (x : ℝ) := |f i x - f i (min x r)|
  let G (x : ℝ) := ∑ i, D i x
  have hc : Continuous G := by unfold G D; fun_prop
  have h0 : G r < ε/2 := by simp [G,D,hε]
  obtain ⟨s,hs,hs'⟩ := ((show ∀ᶠ s in 𝓝[>] r, r < s from self_mem_nhdsWithin).and
    ((gt_mem_nhds hr : ∀ᶠ s in 𝓝 r, s < 1).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds h0))
  let b := min s (r + δ)
  have hb : b ∈ Ioo r 1 := ⟨lt_min hs (by linarith),(min_le_left _ _).trans_lt hs'⟩
  obtain ⟨z,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (har.trans hr).le)
    hc.continuousOn
  let L := |G z|+1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨ν,hν,hν'⟩ := fails b hb (ε/2/L) (by positivity)
  have hn := hB ν hν
  letI := hn.1
  let F := (Icc b 1).indicator (fun _ : ℝ => (1:ℝ))
  have hi : Integrable F ν := (integrable_const _).indicator measurableSet_Icc
  have he : ∫ x, F x ∂ν = ν.real (Icc b 1) := integral_indicator_one measurableSet_Icc
  refine ⟨_,ν,clamp_law har hn,hν,fun i => ?_⟩
  have hm : Measurable (fun x => min x r) := measurable_id.min measurable_const
  rw [integral_map hm.aemeasurable (hf i).aestronglyMeasurable,
    ← integral_sub (law_integral hn (hf i)) (law_integral hn (f := fun x => f i (min x r)) (by fun_prop))]
  have hi' : Integrable (D i) ν := law_integral hn (by unfold D; fun_prop)
  have bound : (∫ x, D i x ∂ν) ≤ ∫ x, ε/2 + L * F x ∂ν := by
    refine integral_mono_ae hi' ((integrable_const _).add (hi.const_mul _)) ?_
    filter_upwards [hn.2] with x hx
    have hD : D i x ≤ G x := Finset.single_le_sum (f := fun j => D j x)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    unfold F
    by_cases h : x ∈ Icc b 1
    · rw [indicator_of_mem h]
      unfold L
      have hu : G x ≤ G z := hmax hx
      linarith [le_abs_self (G z)]
    rw [indicator_of_notMem h,mul_zero,add_zero]
    by_cases hxr : x ≤ r
    · simp [D,min_eq_left hxr]; positivity
    have hxb : x < b := lt_of_not_ge (fun g => h ⟨g,hx.2⟩)
    exact hD.trans (hsmall (y := x) (by rw [Real.dist_eq,abs_of_pos (by linarith : 0 < x-r)]
                                         ; linarith [show b ≤ r + δ from min_le_right _ _])).le
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,he,
    integral_const,probReal_univ,one_smul] at bound
  refine lt_of_le_of_lt (abs_integral_le_integral_abs) (lt_of_le_of_lt bound ?_)
  linarith [(lt_div_iff₀ hL).mp hν']

#print axioms continuous_tests
end Detection
