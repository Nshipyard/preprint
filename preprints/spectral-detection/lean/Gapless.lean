import Bodies
import Sharp
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! An outer component with no endpoint atom, for every strict subcritical promise. -/
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology
noncomputable section
namespace Detection
def ApproachesOne (ν : Measure ℝ) : Prop :=
  (∀ᵐ x ∂ν, x < 1) ∧ ∀ b < (1:ℝ), 0 < ν (Ioi b)

theorem diffuse {s : ℝ} (hs : s < 1) :
    ∃ ν, Law ν s 1 ∧ ApproachesOne ν := by
  have pos {x : ℝ} (hx : x < 1) : 0 < volume (Ioo x 1) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)
  have fin : volume (Ioo s 1) ≠ ⊤ := by rw [Real.volume_Ioo]; finiteness
  let ν := ProbabilityTheory.cond volume (Ioo s 1)
  have h : ∀ᵐ x ∂ν, x ∈ Ioo s 1 := by
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
  refine ⟨ν, ⟨cond_isProbabilityMeasure_of_finite (pos hs).ne' fin,
    h.mono fun _ hx => ⟨hx.1.le,hx.2.le⟩⟩,h.mono fun _ hx => hx.2,?_⟩
  intro b hb
  unfold ν
  rw [cond_apply measurableSet_Ioo]
  apply ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr fin)
  apply ne_of_gt
  apply lt_of_lt_of_le (pos (max_lt hs hb))
  exact measure_mono fun _ hx => ⟨⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩, (le_max_right _ _).trans_lt hx.1⟩

variable {N : ℕ} {a r s η : ℝ}

theorem room (hN : 0 < N) (har : a < r) (hrs : r < s)
    (hη : 0 < η) (hb : η < 2/(1+(detector a r N).eval s)) (ρ : Measure ℝ) :
    ∃ u : ℝ, 0 < u ∧ (∑ i, pos (weight (node a r N) s η
      (fun k => -u * moment ρ k) i)) < 1 := by
  let P := detector a r N
  let v := node a r N
  let w (u : ℝ) := weight v s η (fun k => -u * moment ρ k)
  have hw (i) : w 0 i = η * (Lagrange.basis Finset.univ v i).eval s := by
    simp [w,weight,loss]
  have H : (∑ i, w 0 i) = η := by
    simpa [w] using moments (node_mono hN har) s η (fun k => -(0:ℝ)*moment ρ k) 0 (Nat.zero_le _)
  have V : (∑ i, |w 0 i|) = η * P.eval s := by
    have hi := interpolation (node_mono hN har) s η (fun k => -(0:ℝ)*moment ρ k)
      P (detector_degree a r N)
    simp only [neg_zero,zero_mul,loss,Finset.sum_const_zero,sub_zero] at hi
    rw [← hi]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (fun _ : ℕ => (0:ℝ)) = (fun k => -(0:ℝ) * moment ρ k) by simp]
    change |w 0 i| = w 0 i * P.eval (v i)
    have hp : 0 < w 0 i * P.eval (v i) := by
      rw [hw, mul_assoc, mul_comm _ (P.eval (v i))]
      exact mul_pos hη (basis_pos hN har hrs i)
    have hc : |P.eval (v i)| = 1 := by
      unfold P v
      rw [detector_node hN har, abs_pow,abs_neg,abs_one,one_pow]
    exact (show |w 0 i * P.eval (v i)| = |w 0 i| by rw [abs_mul,hc,mul_one]).symm.trans
      (abs_of_pos hp)
  let F (u : ℝ) := ∑ i, pos (w u i)
  have hF : Continuous F := by
    unfold F w weight loss pos
    fun_prop
  have hf : F 0 < 1 := by
    simp only [F,pos,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,H,V]
    have hp : 1 < P.eval s := detector_gt hN har hrs
    have hh := (lt_div_iff₀ (show 0 < 1+P.eval s by linarith)).mp hb
    linarith
  have ht : ∀ᶠ u in 𝓝[>] (0:ℝ), F u < 1 :=
    (hF.continuousAt.eventually (gt_mem_nhds hf)).filter_mono nhdsWithin_le_nhds
  exact (Filter.Eventually.and (show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin) ht).exists

theorem gapless_match (hN : 0 < N) (har : a < r) (hrs : r < s) (hs : s < 1)
    (hη : 0 < η) (hb : η < 2/(1+(detector a r N).eval s)) :
    ∃ μ ν : Measure ℝ, Law μ a r ∧ Law ν a 1 ∧ ApproachesOne ν ∧
      η ≤ ν.real (Icc s 1) ∧ ∀ k ≤ N, moment μ k = moment ν k := by
  obtain ⟨ρ,hrho,hae,hm⟩ := diffuse hs
  letI := hrho.1
  obtain ⟨u,hu,hp⟩ := room hN har hrs hη hb ρ
  let v := node a r N
  let g (k : ℕ) := -u * moment ρ k
  let w := weight v s η g
  let p (i) := pos (w i)
  let q (i) := neg (w i)
  let b := 1 - ∑ i, p i
  have hpos (i) : 0 ≤ p i := by unfold p pos; linarith [neg_le_abs (w i)]
  have hneg (i) : 0 ≤ q i := by unfold q neg; linarith [le_abs_self (w i)]
  have b0 : 0 ≤ b := sub_nonneg.mpr hp.le
  have M (k) (hk : k ≤ N) :
      (∑ i, q i * (v i)^k) + η*s^k - ∑ i, p i * (v i)^k = g k :=
    matchMoment w (fun i => v i ^ k) η (s^k) (g k)
      (moments (node_mono hN har) s η g k hk)
  have mass_eq : (∑ i, q i) + η + u + b = 1 := by
    have H := M 0 (Nat.zero_le _)
    simp [g,moment] at H
    unfold b
    linarith
  have hv (i) : v i ∈ Icc a r := node_mem har i
  let μ := discrete v p a b
  let ν := discrete v q s η + ENNReal.ofReal u • ρ + ENNReal.ofReal b • Measure.dirac a
  have prob : IsProbabilityMeasure ν := by
    constructor
    have hq : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => hneg i
    simp only [ν, discrete,Measure.add_apply, Measure.finsetSum_apply,
      Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hneg i),
      ← ENNReal.ofReal_add (Finset.sum_nonneg (fun i _ => hneg i)) hη.le,
      ← ENNReal.ofReal_add (add_nonneg hq hη.le) hu.le, ← ENNReal.ofReal_add (add_nonneg (add_nonneg hq hη.le) hu.le) b0,
      mass_eq, ENNReal.ofReal_one]
  have ha : a < 1 := har.trans (hrs.trans hs)
  have hn : ∀ᵐ x ∂ν, a ≤ x ∧ x < 1 := by
    simp only [ν, discrete, ae_add_measure_iff,ae_finsetSum_measure_iff]
    refine ⟨⟨⟨fun i _ => Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩,
      Measure.ae_smul_measure ?_ _⟩, Measure.ae_smul_measure ?_ _⟩
    · simpa only [ae_dirac_eq,Filter.eventually_pure] using
        And.intro (hv i).1 ((hv i).2.trans_lt (hrs.trans hs))
    · simpa only [ae_dirac_eq,Filter.eventually_pure] using And.intro (har.trans hrs).le hs
    · filter_upwards [hae,hrho.2] with x hx hx'
      exact ⟨(har.trans hrs).le.trans hx'.1,hx⟩
    · simp [ae_dirac_eq,ha]
  refine ⟨μ,ν,discrete_law hv hpos ⟨le_rfl,har.le⟩ b0 (by unfold b;ring),
    ⟨prob,hn.mono fun _ hx => ⟨hx.1,hx.2.le⟩⟩, ⟨hn.mono fun _ hx => hx.2,?_⟩,?_,?_⟩
  · intro t ht
    have h := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hu).ne' (hm t ht).ne'
    simp only [ν, Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    exact lt_of_lt_of_le h (le_trans le_add_self le_self_add)
  · rw [Measure.real_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    simp only [ν,discrete,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
      Measure.dirac_apply_of_mem (show s ∈ Icc s 1 from ⟨le_rfl,hs.le⟩),mul_one]
    exact le_trans (le_trans le_add_self le_self_add) le_self_add
  · intro k hk
    let f := fun x : ℝ => x^k
    have hi (z c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac z) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hl := (law_integral hrho (f := f) (by unfold f;fun_prop)).smul_measure
      (ENNReal.ofReal_ne_top (r := u))
    have hd : Integrable f (discrete v q s η) :=
      (integrable_finsetSum_measure.mpr fun i _ => hi (v i) (q i)).add_measure (hi s η)
    change (∫ x, f x ∂μ) = ∫ x, f x ∂ν
    unfold μ ν
    rw [integral_add_measure (hd.add_measure hl) (hi a b),integral_add_measure hd hl,
      discrete_test _ _ _ _ hpos b0,discrete_test _ _ _ _ hneg hη.le,
      integral_smul_measure,integral_smul_measure,integral_dirac,
      ENNReal.toReal_ofReal hu.le, ENNReal.toReal_ofReal b0,smul_eq_mul,smul_eq_mul]
    have H := M k hk
    unfold g moment at H
    unfold f
    linarith

#print axioms gapless_match
end Detection
