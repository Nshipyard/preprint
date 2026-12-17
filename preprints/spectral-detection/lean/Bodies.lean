import Laws
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.LocallyConvex.Separation

/-! Compact moment bodies and addition of probability laws. -/
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Detection
abbrev Vec (N : ℕ) := Fin (N+1) → ℝ
def curve (N : ℕ) (x : ℝ) : Vec N := fun i => x ^ i.val
def vec (N : ℕ) (μ : Measure ℝ) : Vec N := fun i => moment μ i.val

variable {X : Type} [MeasurableSpace X] {u v : ℝ}
def mix (u v : ℝ) (μ ν : Measure X) : Measure X :=
  ENNReal.ofReal u • μ + ENNReal.ofReal v • ν

theorem mix_prob (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1) : IsProbabilityMeasure (mix u v μ ν) := by
  constructor
  simp [mix, ← ENNReal.ofReal_add hu hv, hs]

theorem mix_int {μ ν : Measure X} {f : X → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : Integrable f μ) (hn : Integrable f ν) :
    ∫ x, f x ∂mix u v μ ν = u * (∫ x, f x ∂μ) + v * (∫ x, f x ∂ν) := by
  unfold mix
  rw [integral_add_measure (hm.smul_measure ENNReal.ofReal_ne_top)
      (hn.smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hv]

variable {N : ℕ} {a b r s : ℝ} {μ ν : Measure ℝ}
theorem mix_law (hμ : Law μ a b) (hν : Law ν a b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1) : Law (mix u v μ ν) a b := by
  letI := hμ.1
  letI := hν.1
  exact ⟨mix_prob μ ν hu hv hs, ae_add_measure_iff.mpr
    ⟨Measure.ae_smul_measure hμ.2 _, Measure.ae_smul_measure hν.2 _⟩⟩

theorem vec_mix (N : ℕ) (hμ : Law μ a b) (hν : Law ν a b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    vec N (mix u v μ ν) = u • vec N μ + v • vec N ν := by
  funext i
  exact mix_int (f := fun x : ℝ => x^i.val) hu hv
    (law_integral hμ (by fun_prop)) (law_integral hν (by fun_prop))

def body (N : ℕ) (a b : ℝ) : Set (Vec N) :=
  Set.range (fun μ : ProbabilityMeasure (Icc a b) =>
    fun i : Fin (N+1) => ∫ x : Icc a b, (x : ℝ)^i.val ∂(μ : Measure (Icc a b)))

theorem compact_body (N : ℕ) (a b : ℝ) : IsCompact (body N a b) := by
  apply isCompact_range
  apply continuous_pi
  intro i
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun x => (x : ℝ)^i.val, by fun_prop⟩ : C(Icc a b, ℝ))

theorem convex_body (N : ℕ) (a b : ℝ) : Convex ℝ (body N a b) := by
  rintro _ ⟨μ,rfl⟩ _ ⟨ν,rfl⟩ u v hu hv hs
  refine ⟨⟨mix u v (μ : Measure _) (ν : Measure _), mix_prob _ _ hu hv hs⟩, ?_⟩
  funext i
  have hc : Continuous (fun x : Icc a b => (x : ℝ)^i.val) := by fun_prop
  exact mix_int hu hv (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem curve_mem (N : ℕ) {x : ℝ} (hx : x ∈ Icc a b) : curve N x ∈ body N a b := by
  refine ⟨⟨Measure.dirac (⟨x,hx⟩ : Icc a b), inferInstance⟩, ?_⟩
  funext i
  exact integral_dirac (fun y : Icc a b => (y : ℝ)^i.val) ⟨x,hx⟩

theorem body_law {y : Vec N} (hy : y ∈ body N a b) :
    ∃ μ, Law μ a b ∧ vec N μ = y := by
  obtain ⟨μ,rfl⟩ := hy
  have hm : Measurable (fun x : Icc a b => (x : ℝ)) := measurable_subtype_coe
  refine ⟨Measure.map (fun x : Icc a b => (x : ℝ)) (μ : Measure _), ⟨?_,?_⟩,?_⟩
  · exact Measure.isProbabilityMeasure_map hm.aemeasurable
  · apply (ae_map_iff (p := fun x => x ∈ Icc a b) hm.aemeasurable measurableSet_Icc).mpr
    exact Filter.Eventually.of_forall fun x => x.property
  · funext i
    exact integral_map hm.aemeasurable
      (f := fun x : ℝ => x^i.val) (by fun_prop)

theorem tail_mix (hμ : Law μ s 1) (hν : Law ν a 1) (has : a ≤ s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1) :
    Law (mix u v μ ν) a 1 ∧ u ≤ (mix u v μ ν).real (Icc s 1) := by
  have hm : Law μ a 1 := ⟨hμ.1, hμ.2.mono fun _ hx => ⟨has.trans hx.1,hx.2⟩⟩
  letI := hμ.1
  letI := hν.1
  refine ⟨mix_law hm hν hu hv hs, ?_⟩
  rw [← integral_indicator_one measurableSet_Icc, mix_int (f := (Icc s 1).indicator (1 : ℝ → ℝ)) hu hv
    ((integrable_const (1:ℝ)).indicator measurableSet_Icc)
    ((integrable_const (1:ℝ)).indicator measurableSet_Icc)]
  have h : (∫ x, (Icc s 1).indicator (1 : ℝ → ℝ) x ∂μ) = 1 := by
    calc
      _ = ∫ _ : ℝ, (1:ℝ) ∂μ := integral_congr_ae
        (hμ.2.mono fun _ hx => Set.indicator_of_mem hx _)
      _ = _ := by simp
  rw [h, integral_indicator_one measurableSet_Icc, mul_one]
  exact le_add_of_nonneg_right (mul_nonneg hv measureReal_nonneg)

#print axioms compact_body
#print axioms convex_body
#print axioms tail_mix
end Detection
