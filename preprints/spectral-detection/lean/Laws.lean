import Mathlib.Topology.Algebra.Polynomial
import Detection
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree

open MeasureTheory Finset Polynomial
noncomputable section
namespace Detection
def Law (μ : Measure ℝ) (a b : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ x ∂μ, x ∈ Set.Icc a b

def moment (μ : Measure ℝ) (k : ℕ) := ∫ x, x^k ∂μ

def Shared (μ ν : Measure ℝ) (N : ℕ) (e : ℕ → ℝ) : Prop :=
  ∃ y : ℕ → ℝ, ∀ k ≤ N, |moment μ k - y k| ≤ e k ∧ |moment ν k - y k| ≤ e k

def Feasible (a r s : ℝ) (N : ℕ) (e : ℕ → ℝ) (h : ℝ) : Prop :=
  ∃ μ ν : Measure ℝ, Law μ a r ∧ Law ν a 1 ∧ Shared μ ν N e ∧ ν.real (Set.Icc s 1) = h

variable {ι : Type} [Fintype ι]

def discrete (v w : ι → ℝ) (t b : ℝ) : Measure ℝ :=
  (∑ i, ENNReal.ofReal (w i) • Measure.dirac (v i)) + ENNReal.ofReal b • Measure.dirac t

theorem discrete_law {v w : ι → ℝ} {l r t b : ℝ}
    (hv : ∀ i, v i ∈ Set.Icc l r) (hw : ∀ i, 0 ≤ w i)
    (ht : t ∈ Set.Icc l r) (hb : 0 ≤ b) (htot : ∑ i, w i + b = 1) :
    Law (discrete v w t b) l r := by
  unfold Law discrete
  constructor
  · constructor
    simp only [Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),
      ← ENNReal.ofReal_add (sum_nonneg (fun i _ => hw i)) hb, htot, ENNReal.ofReal_one]
  · rw [ae_add_measure_iff, ae_finsetSum_measure_iff]
    constructor
    · intro i _
      exact Measure.ae_smul_measure (by simpa [ae_dirac_eq] using hv i) _
    · exact Measure.ae_smul_measure (by simpa [ae_dirac_eq] using ht) _

theorem discrete_test (v w : ι → ℝ) (t b : ℝ) (hw : ∀ i, 0 ≤ w i) (hb : 0 ≤ b)
    (f : ℝ → ℝ) :
    ∫ x, f x ∂discrete v w t b = (∑ i, w i * f (v i)) + b * f t := by
  have hi (u c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac u) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold discrete
  rw [integral_add_measure (integrable_finsetSum_measure.mpr (fun i _ => hi (v i) (w i)))
      (hi t b), integral_finsetSum_measure (fun i _ => hi (v i) (w i))]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal (hw _)]

theorem law_integral {μ : Measure ℝ} {a b : ℝ} (hμ : Law μ a b)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  letI := hμ.1
  have h : IntegrableOn f (Set.Icc a b) μ := hf.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ.2] at h

theorem poly_integral {μ : Measure ℝ} {a b : ℝ} (hμ : Law μ a b)
    (P : ℝ[X]) {N : ℕ} (hp : P.natDegree ≤ N) :
    ∫ x, P.eval x ∂μ = ∑ k ∈ range (N+1), P.coeff k * moment μ k := by
  have hi (k : ℕ) : Integrable (fun x : ℝ => P.coeff k * x^k) μ :=
    law_integral hμ (by fun_prop)
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  rw [integral_finsetSum _ (fun k _ => hi k)]
  simp only [integral_const_mul, moment]

theorem outer_bound {a r s : ℝ} {ν : Measure ℝ} (hν : Law ν a 1)
    (P : ℝ[X]) (hp : ∀ x ∈ Set.Icc a r, |P.eval x| ≤ 1)
    (hu : ∀ x ≥ r, 1 ≤ P.eval x) (ht : ∀ x ≥ s, P.eval s ≤ P.eval x) :
    ν.real (Set.Icc s 1) * P.eval s - (1 - ν.real (Set.Icc s 1)) ≤ ∫ x, P.eval x ∂ν := by
  letI := hν.1
  let F := (Set.Icc s 1).indicator (fun _ : ℝ => (1:ℝ))
  have hi : Integrable F ν := (integrable_const (1:ℝ)).indicator measurableSet_Icc
  have he : ∫ x, F x ∂ν = ν.real (Set.Icc s 1) := integral_indicator_one measurableSet_Icc
  have hj : (∫ x, (P.eval s+1)*F x - 1 ∂ν) ≤ ∫ x, P.eval x ∂ν := by
    refine integral_mono_ae ((hi.const_mul _).sub (integrable_const _))
      (law_integral hν P.continuous) ?_
    filter_upwards [hν.2] with x hx
    dsimp [F]
    by_cases h : x ∈ Set.Icc s 1
    · rw [Set.indicator_of_mem h]
      linarith [ht x h.1]
    · rw [Set.indicator_of_notMem h]
      rcases le_total x r with hxr|hrx
      · linarith [(abs_le.mp (hp x ⟨hx.1,hxr⟩)).1]
      · linarith [hu x hrx]
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, he] at hj
  simp only [integral_const, probReal_univ, one_smul] at hj
  linarith

#print axioms discrete_law
#print axioms discrete_test
#print axioms outer_bound
end Detection
