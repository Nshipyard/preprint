import Stretched

/-! Loss in terms of three observations and a counterexample to finite extrapolation. -/
open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace Detection

theorem log_ratio {C : ℝ → ℝ} {t : ℝ} (h₁ : 0 < C t)
    (h₂ : 0 < C (2*t)) (h₄ : 0 < C (4*t)) :
    lossK C t = log (C t ^ 2 * C (4*t) / C (2*t)^3) / log 2 := by
  unfold lossK slope
  rw [show 2*(2*t) = 4*t by ring,log_div h₁.ne' h₂.ne',log_div h₂.ne' h₄.ne',
    log_div (by positivity) (by positivity),log_mul (by positivity) h₄.ne',log_pow,log_pow]
  ring

theorem shifted_edge {ν ρ : Measure ℝ} (hν : Spectrum ν) (hρ : Spectrum ρ) (d : ℝ)
    (h : ∀ t > 0, Ctime ρ t = exp (-d*t)*Ctime ν t) : edge ρ = d + edge ν := by
  apply tendsto_nhds_unique (edge_limit hρ)
  apply (tendsto_const_nhds.add (edge_limit hν)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [rate,rate,h t ht,log_mul (exp_pos _).ne' (time_pos hν ht).ne',log_exp]
  field_simp
  ring

/-- Any finite collection of positive sampling times can pass the same proposed
bound B > 5 although the dyadic future diverges, even at a prescribed edge. -/
theorem finite_pass {ι : Type} [Fintype ι] (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    {B : ℝ} (hb : 5 < B) (d : ℝ) :
    ∃ ν : Measure ℝ, Spectrum ν ∧ edge ν = d ∧ (∀ i, lossK (Ctime ν) (t i) < B) ∧
      Tendsto (lossK (Ctime ν)) atTop atTop := by
  have hf : ∀ᶠ c in 𝓝 (0:ℝ), ∀ i, lossK (stretch c) (t i) < B := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun c => lossK (stretch c) (t i)) := by
      simp only [lossK,stretch_slope _ (ht i),stretch_slope _ (show 0 < 2*t i by have := ht i; positivity)]
      fun_prop
    have hs : lossK (stretch 0) (t i) < B := by
      rw [← shifted_loss 0 0 (ht i),power_loss _ (ht i)]
      exact hb
    exact hc.continuousAt.eventually (gt_mem_nhds hs)
  obtain ⟨c,hc,hsmall⟩ := ((show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin).and
    (hf.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ν,hν,hm,he⟩ := physical_example hc d
  have heq (u : ℝ) (hu : 0 < u) : lossK (Ctime ν) u = lossK (stretch c) u := by
    rw [← shifted_loss c d hu]
    simp only [lossK,slope,he u hu,he (2*u) (by positivity),he (2*(2*u)) (by positivity)]
  refine ⟨ν,hν,hm,fun i => (heq _ (ht i)).trans_lt (hsmall i),?_⟩
  apply (stretch_diverges hc).2.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  exact (heq u hu).symm

#print axioms log_ratio
#print axioms shifted_edge
#print axioms finite_pass
end Detection
