import Links
import Adj
open MeasureTheory Measure
noncomputable section
namespace Wilson
variable {V E G : Type*} [Fintype E] [Fintype V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (src dst : E → V)
  (μ : Measure (E → G)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  (ν : Measure (V → G)) [IsProbabilityMeasure ν] [ν.IsInvInvariant]

omit [Fintype E] [Fintype V] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [IsProbabilityMeasure μ] in
theorem preserve (h : V → G) (g : (E → G) → ℝ) :
    (∫ x, g (gauge src dst h x) ∂μ) = ∫ x, g x ∂μ := by
  let a : E → G := fun e => h (src e)
  let b : E → G := fun e => (h (dst e))⁻¹
  change (∫ x, g ((a * x) * b) ∂μ) = _
  exact (integral_mul_left_eq_self (μ := μ) (fun x => g (x*b)) a).trans
    (integral_mul_right_eq_self g b)

theorem gauge_positive {I : Type*} [Fintype I] {v : I → G → ℝ}
    (hv : ∀ i, Continuous (v i)) {d f : (E → G) → ℝ}
    (hd : Continuous d) (hf : Continuous f) :
    0 ≤ pair μ f (transfer μ ν (gauge src dst) (feature v) d f) := by
  apply transfer_positive μ ν _ _ (continuous_gauge src dst) hd hf
  · exact project_adjoint μ ν _ (continuous_gauge src dst) (cancel src dst) (preserve src dst μ)
  · exact fun p => (hv p.2).comp (continuous_apply p.1)

end Wilson
end
