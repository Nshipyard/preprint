import Gapless

/-! Relative interior in the hyperplane y₀ = 1. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Detection
variable {N : ℕ} {a r : ℝ}

def InteriorRecord (a r : ℝ) (y : Vec N) : Prop :=
  y 0 = 1 ∧ ∀ᶠ z in 𝓝 y, z 0 = 1 → ∃ μ, Law μ a r ∧ vec N μ = z

theorem interior_exists (hN : 0 < N) (har : a < r) :
    ∃ y : Vec N, InteriorRecord a r y := by
  let v := node a r N
  let c : ℝ := 1 / (N+1:ℝ)
  let y : Vec N := fun i => ∑ j, c * (v j)^i.val
  have hy : y 0 = 1 := by simp [y,c]; field_simp
  let g (z : Vec N) (k : ℕ) := if h : k < N+1 then y ⟨k,h⟩ - z ⟨k,h⟩ else 0
  let w (z : Vec N) (j) := c + weight v 0 0 (g z) j
  have hp : ∀ᶠ z in 𝓝 y, ∀ j, 0 < w z j := by
    rw [Filter.eventually_all]
    intro j
    have hc : Continuous (fun z => w z j) := by
      have hg (k) : Continuous (fun z => g z k) := by
        unfold g
        split <;> fun_prop
      unfold w weight loss
      fun_prop
    have h : 0 < w y j := by
      have hz : g y = fun _ => 0 := by funext k; simp [g]
      simp [w,hz,weight,loss,c]; positivity
    exact hc.continuousAt.eventually (lt_mem_nhds h)
  refine ⟨y,hy,?_⟩
  filter_upwards [hp] with z hz hz0
  have hsum (i : Fin (N+1)) : ∑ j, w z j * (v j)^i.val = z i := by
    simp only [w,add_mul,Finset.sum_add_distrib]
    rw [moments (node_mono hN har) 0 0 (g z) i.val (Nat.le_of_lt_succ i.isLt)]
    simp [g,Nat.le_of_lt_succ i.isLt,y]
  have htot : ∑ j, w z j + 0 = 1 := by simpa [hz0] using hsum 0
  have hw (j) := (hz j).le
  exact ⟨_, discrete_law (v := v) (fun i => node_mem har i) hw ⟨le_rfl,har.le⟩ le_rfl htot,
    funext fun i => by
      unfold vec moment
      rw [discrete_test _ _ _ _ hw le_rfl]
      simpa using hsum i⟩

theorem interior_imitation (har : a < r) (hr : r < 1)
    {y : Vec N} (hy : InteriorRecord a r y) :
    ∃ ν, Law ν a 1 ∧ ApproachesOne ν ∧ vec N ν = y := by
  obtain ⟨ρ,hρ,he,hm⟩ := diffuse hr
  letI := hρ.1
  let z (u : ℝ) : Vec N := fun i => (y i - u * vec N ρ i)/(1-u)
  have hc : ContinuousAt z 0 := by
    apply continuousAt_pi.mpr
    intro i
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have ht : Tendsto z (𝓝 0) (𝓝 y) := by
    have hz : z 0 = y := by ext i; simp [z]
    exact hz ▸ (show Tendsto z (𝓝 0) (𝓝 (z 0)) from hc)
  obtain ⟨u,hu,hu',hw⟩ := (Filter.Eventually.and
    (show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin)
    (((gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ u in 𝓝 (0:ℝ), u < 1).and
      (ht.eventually hy.2)).filter_mono nhdsWithin_le_nhds)).exists
  have hd := sub_pos.mpr hu'
  obtain ⟨μ,hμ,hv⟩ := hw (by simp [z,hy.1,vec,moment,hd.ne'])
  have h₁ : Law μ a 1 := ⟨hμ.1,hμ.2.mono fun _ h => ⟨h.1,h.2.trans hr.le⟩⟩
  have h₂ : Law ρ a 1 := ⟨hρ.1,hρ.2.mono fun _ h => ⟨har.le.trans h.1,h.2⟩⟩
  refine ⟨_,mix_law h₁ h₂ hd.le hu.le (sub_add_cancel _ _),⟨?_,?_⟩,?_⟩
  · exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure
      (hμ.2.mono fun _ h => h.2.trans_lt hr) _,Measure.ae_smul_measure he _⟩
  · intro b hb
    simp only [mix,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hu).ne' (hm b hb).ne') le_add_self
  · rw [vec_mix N h₁ h₂ hd.le hu.le,hv]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,z]
    field_simp
    ring

#print axioms interior_exists
#print axioms interior_imitation
end Detection
