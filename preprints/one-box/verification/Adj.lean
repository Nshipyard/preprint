import Operator
open MeasureTheory Measure
noncomputable section
namespace Wilson
variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [CompactSpace H] [SecondCountableTopology H] [MeasurableInv H]
  (ν : Measure H) [IsProbabilityMeasure ν] [ν.IsInvInvariant] (act : H → X → X)

theorem project_adjoint (ha : Continuous (Function.uncurry act))
    (cancel : ∀ h x, act h⁻¹ (act h x) = x)
    (preserve : ∀ h (g : X → ℝ), (∫ x, g (act h x) ∂μ) = ∫ x, g x ∂μ)
    (a b : X → ℝ) (ca : Continuous a) (cb : Continuous b) :
    pair μ a (project ν act b) = pair μ (project ν act a) b := by
  have left : Continuous (Function.uncurry (fun x h => a x * b (act h x))) :=
    (ca.comp continuous_fst).mul (cb.comp (ha.comp continuous_swap))
  have right : Continuous (Function.uncurry (fun x h => a (act h x) * b x)) :=
    (ca.comp (ha.comp continuous_swap)).mul (cb.comp continuous_fst)
  unfold pair project
  simp_rw [← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap (integ left), integral_integral_swap (integ right)]
  rw [← integral_inv_eq_self (fun h => ∫ x, a (act h x) * b x ∂μ) ν]
  apply integral_congr_ae
  apply ae_of_all
  intro h
  dsimp only
  rw [← preserve h (fun x => a (act h⁻¹ x) * b x)]
  simp_rw [cancel]

end Wilson
end
