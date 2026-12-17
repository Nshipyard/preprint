import Laws
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp

/-! Visibility for arbitrary classes of spectral probability measures.
The classifier can only inspect a finite vector of readings, with y₀ fixed to 1. -/

open MeasureTheory

namespace Detection

def Reads (μ : Measure ℝ) (N : ℕ) (ε : ℝ) (y : Fin (N+1) → ℝ) : Prop :=
  y 0 = 1 ∧ ∀ i : Fin (N+1), |moment μ i.val - y i| ≤ ε

/-- Acceptance means classifying the input as belonging to the alternative. -/
def Robust (a r : ℝ) (B : Set (Measure ℝ)) : Prop :=
  ∃ (N : ℕ) (ε : ℝ), 0 < ε ∧ ∃ accept : (Fin (N+1) → ℝ) → Prop,
    (∀ μ, Law μ a r → ∀ y, Reads μ N ε y → ¬ accept y) ∧
    (∀ ν ∈ B, ∀ y, Reads ν N ε y → accept y)

variable {a r s x δ : ℝ} {μ ν : Measure ℝ} {B : Set (Measure ℝ)}

theorem moment_le_endpoint (ha : 0 ≤ a) (hμ : Law μ a r) (k : ℕ) :
    moment μ k ≤ r^k := by
  letI := hμ.1
  have h : (∫ x, x^k ∂μ) ≤ ∫ _ : ℝ, r^k ∂μ := by
    refine integral_mono_ae (law_integral hμ (by fun_prop)) (integrable_const _) ?_
    filter_upwards [hμ.2] with x hx
    exact pow_le_pow_left₀ (ha.trans hx.1) hx.2 k
  simpa only [moment, integral_const, probReal_univ, one_smul] using h

theorem moment_ge_outer (ha : 0 ≤ a) (hs : 0 ≤ s) (hν : Law ν a 1) (k : ℕ) :
    ν.real (Set.Icc s 1) * s^k ≤ moment ν k := by
  letI := hν.1
  let F := (Set.Icc s 1).indicator (fun _ : ℝ => (1:ℝ))
  have hi : Integrable F ν := (integrable_const (1:ℝ)).indicator measurableSet_Icc
  have he : ∫ x, F x ∂ν = ν.real (Set.Icc s 1) := integral_indicator_one measurableSet_Icc
  have h : (∫ x, s^k * F x ∂ν) ≤ ∫ x, x^k ∂ν := by
    refine integral_mono_ae (hi.const_mul _) (law_integral hν (by fun_prop)) ?_
    filter_upwards [hν.2] with x hx
    dsimp [F]
    by_cases h : x ∈ Set.Icc s 1
    · rw [Set.indicator_of_mem h, mul_one]
      exact pow_le_pow_left₀ hs h.1 k
    · rw [Set.indicator_of_notMem h, mul_zero]
      exact pow_nonneg (ha.trans hx.1) k
  rw [integral_const_mul, he, mul_comm] at h
  exact h

/-- A telescoping bound for powers on the unit interval, with no derivative estimates. -/
private theorem pow_shift (hr : 0 ≤ r) (hrx : r ≤ x) (hx : x ≤ 1) (k : ℕ) :
    x^k - r^k ≤ k * (x-r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := mul_le_mul_of_nonneg_right
      (pow_le_one₀ (n := k) (hr.trans hrx) hx) (sub_nonneg.mpr hrx)
    have h₂ := mul_le_mul_of_nonneg_right (hrx.trans hx)
      (sub_nonneg.mpr (pow_le_pow_left₀ hr hrx k))
    rw [pow_succ, pow_succ, Nat.cast_succ]
    nlinarith only [ih, h₁, h₂]

theorem clamp_law (har : a < r) (hν : Law ν a 1) :
    Law (ν.map (fun x => min x r)) a r := by
  letI := hν.1
  have hm : Measurable (fun x => min x r) := measurable_id.min measurable_const
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_⟩
  rw [ae_map_iff hm.aemeasurable (show MeasurableSet {x | x ∈ Set.Icc a r}
    from measurableSet_Icc)]
  filter_upwards [hν.2] with x hx
  exact ⟨le_min hx.1 har.le, min_le_right x r⟩

theorem clamp_error (ha : 0 ≤ a) (har : a < r) (hν : Law ν a 1)
    (hδ : 0 < δ) (k : ℕ) :
    |moment ν k - moment (ν.map (fun x => min x r)) k| ≤
      k*δ + ν.real (Set.Icc (r+δ) 1) := by
  letI := hν.1
  let F := (Set.Icc (r+δ) 1).indicator (fun _ : ℝ => (1:ℝ))
  have hi : Integrable F ν := (integrable_const (1:ℝ)).indicator measurableSet_Icc
  have he : ∫ x, F x ∂ν = ν.real (Set.Icc (r+δ) 1) :=
    integral_indicator_one measurableSet_Icc
  have hm : Measurable (fun x => min x r) := measurable_id.min measurable_const
  have hp : Integrable (fun x : ℝ => x^k) ν := law_integral hν (by fun_prop)
  have hq : Integrable (fun x : ℝ => (min x r)^k) ν := law_integral hν (by fun_prop)
  have hr := ha.trans har.le
  have hle : (∫ x, (min x r)^k ∂ν) ≤ ∫ x, x^k ∂ν := by
    refine integral_mono_ae hq hp ?_
    filter_upwards [hν.2] with x hx
    exact pow_le_pow_left₀ (le_min (ha.trans hx.1) hr) (min_le_left x r) k
  have hb : (∫ x, x^k - (min x r)^k ∂ν) ≤ ∫ x, k*δ + F x ∂ν := by
    refine integral_mono_ae (hp.sub hq) ((integrable_const _).add hi) ?_
    filter_upwards [hν.2] with x hx
    dsimp [F]
    by_cases h : x ∈ Set.Icc (r+δ) 1
    · rw [Set.indicator_of_mem h]
      have hd : 0 ≤ (k:ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
      linarith [pow_le_one₀ (n := k) (ha.trans hx.1) hx.2,
        pow_nonneg (le_min (ha.trans hx.1) hr) k]
    · rw [Set.indicator_of_notMem h, add_zero]
      by_cases hxr : x ≤ r
      · rw [min_eq_left hxr, sub_self]
        exact mul_nonneg (Nat.cast_nonneg _) hδ.le
      · have hsmall : x < r + δ := lt_of_not_ge (fun g => h ⟨g, hx.2⟩)
        rw [min_eq_right (le_of_not_ge hxr)]
        exact (pow_shift hr (le_of_not_ge hxr) hx.2 k).trans
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  rw [integral_sub hp hq, integral_add (integrable_const _) hi, he] at hb
  unfold moment
  rw [integral_map hm.aemeasurable (show AEStronglyMeasurable (fun x : ℝ => x^k)
    (ν.map (fun x => min x r)) from (continuous_id.pow k).aestronglyMeasurable),
    abs_of_nonneg (sub_nonneg.mpr hle)]
  simpa only [integral_const, probReal_univ, one_smul] using hb

/-- Theorem 1. The necessity proof uses the entire cutoff class as null. -/
theorem visibility (ha : 0 ≤ a) (har : a < r) (hr : r < 1)
    (hB : ∀ ν ∈ B, Law ν a 1) :
    Robust a r B ↔ ∃ s ∈ Set.Ioo r 1, ∃ η : ℝ, 0 < η ∧
      ∀ ν ∈ B, η ≤ ν.real (Set.Icc s 1) := by
  constructor
  · rintro ⟨N, ε, hε, accept, hnull, halt⟩
    let δ := min ((1-r)/2) (ε/((N:ℝ)+1))
    have hp : 0 < (N:ℝ)+1 := by positivity
    have hδ : 0 < δ := lt_min (by linarith) (div_pos hε hp)
    have hcost : δ*((N:ℝ)+1) ≤ ε := (le_div_iff₀ hp).mp (min_le_right _ _)
    have hsmall : δ ≤ (1-r)/2 := min_le_left _ _
    refine ⟨r+δ, ⟨by linarith, by linarith⟩, δ, hδ, ?_⟩
    intro ν hν
    by_contra! hbad
    let μ := ν.map (fun x => min x r)
    have hμ : Law μ a r := clamp_law har (hB ν hν)
    letI := hμ.1
    let y : Fin (N+1) → ℝ := fun i => moment μ i.val
    have hz : y 0 = 1 := by simp [y, moment]
    have hm : Reads μ N ε y := by
      refine ⟨hz, fun i => ?_⟩
      change |moment μ i.val - moment μ i.val| ≤ ε
      rw [sub_self, abs_zero]
      exact hε.le
    apply hnull μ hμ y hm
    apply halt ν hν y
    refine ⟨hz, fun i => ?_⟩
    apply (clamp_error ha har (hB ν hν) hδ i.val).trans
    have hi : (i.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr i.is_le
    nlinarith only [hcost, hbad, mul_le_mul_of_nonneg_right hi hδ.le]
  · rintro ⟨s, hs, η, hη, hmass⟩
    have hs0 : 0 < s := (ha.trans_lt har).trans hs.1
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hη ((div_lt_one hs0).mpr hs.1)
    rw [div_pow, div_lt_iff₀ (pow_pos hs0 N)] at hN
    let ε := (η*s^N-r^N)/4
    let cutoff := (η*s^N+r^N)/2
    refine ⟨N, ε, by unfold ε; linarith, fun y => cutoff < y (Fin.last N), ?_, ?_⟩
    · intro μ hμ y hy
      have h : |moment μ N - y (Fin.last N)| ≤ ε := hy.2 (Fin.last N)
      change ¬ cutoff < y (Fin.last N)
      unfold cutoff
      unfold ε at h
      linarith [(abs_le.mp h).1, moment_le_endpoint ha hμ N]
    · intro ν hν y hy
      have h : |moment ν N - y (Fin.last N)| ≤ ε := hy.2 (Fin.last N)
      have hl := (mul_le_mul_of_nonneg_right (hmass ν hν) (pow_pos hs0 N).le).trans
        (moment_ge_outer ha hs0.le (hB ν hν) N)
      change cutoff < y (Fin.last N)
      unfold cutoff
      unfold ε at h
      linarith [(abs_le.mp h).2]

#print axioms clamp_law
#print axioms clamp_error
#print axioms visibility

end Detection
