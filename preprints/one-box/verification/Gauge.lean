import WilsonForm
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Measure
noncomputable section
namespace Wilson

variable {E V G : Type*} [Group G]

def gauge (src dst : E → V) (h : V → G) (u : E → G) (e : E) :=
  h (src e) * u e * (h (dst e))⁻¹

theorem gauge_mul (src dst : E → V) (h k : V → G) (u : E → G) :
    gauge src dst h (gauge src dst k u) = gauge src dst (h*k) u := by
  funext e
  simp [gauge, mul_assoc]

theorem plaquette (src dst : E → V) (h : V → G) (u v : E → G) (e : E) :
    u e * (gauge src dst h v e)⁻¹ =
    u e * h (dst e) * (v e)⁻¹ * (h (src e))⁻¹ := by
  simp [gauge, mul_assoc]

variable {X H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul H]
  (ν : Measure H) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]
  (act : H → X → X)

def project (f : X → ℝ) (x : X) := ∫ h, f (act h x) ∂ν

omit [IsProbabilityMeasure ν] in
theorem invariant (law : ∀ h k x, act h (act k x) = act (h*k) x)
    (f : X → ℝ) (k : H) (x : X) :
    project ν act f (act k x) = project ν act f x := by
  unfold project
  simp_rw [law]
  exact integral_mul_right_eq_self (fun h => f (act h x)) k

theorem idempotent (law : ∀ h k x, act h (act k x) = act (h*k) x) (f : X → ℝ) :
    project ν act (project ν act f) = project ν act f := by
  funext x
  unfold project at *
  have hp := invariant ν act law f
  unfold project at hp
  simp_rw [hp]
  simp

variable [TopologicalSpace H] [BorelSpace H] [CompactSpace H] [SecondCountableTopology H]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]

omit [MeasurableMul H] [ν.IsMulRightInvariant] [Group H] [SecondCountableTopology H] in
theorem contP (ha : Continuous (Function.uncurry act)) {f : X → ℝ} (hf : Continuous f) :
    Continuous (project ν act f) := by
  have h : Continuous (Function.uncurry (fun x h => f (act h x))) :=
    hf.comp (ha.comp continuous_swap)
  change Continuous (fun x => ∫ h, f (act h x) ∂ν)
  simpa only [MeasureTheory.setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := ν) h isCompact_univ)

end Wilson
end
