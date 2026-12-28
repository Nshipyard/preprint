import Transfer
import Mathlib.Topology.ContinuousMap.Algebra

open MeasureTheory Measure
noncomputable section
namespace Wilson
variable {X H I : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [CompactSpace H]
  (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure H) [IsProbabilityMeasure ν]
  {act : H → X → X} (ha : Continuous (Function.uncurry act))
  [Fintype I] {v : I → X → ℝ} (hv : ∀ i, Continuous (v i))

def mulC (d : C(X, ℝ)) : C(X, ℝ) →ₗ[ℝ] C(X, ℝ) where
  toFun f := d * f
  map_add' f g := mul_add d f g
  map_smul' c f := by ext x; simp

def Pmap (ha : Continuous (Function.uncurry act)) : C(X, ℝ) →ₗ[ℝ] C(X, ℝ) where
  toFun f := ⟨project ν act f, contP ν act ha f.continuous⟩
  map_add' f g := by
    ext x
    change (∫ h, f (act h x) + g (act h x) ∂ν) = _
    have cx : Continuous (fun h => act h x) := ha.comp (continuous_id.prodMk continuous_const)
    exact integral_add (integ (f.continuous.comp cx)) (integ (g.continuous.comp cx))
  map_smul' c f := by
    ext x
    exact integral_const_mul c (fun h => f (act h x))

def Kmap (hv : ∀ i, Continuous (v i)) : C(X, ℝ) →ₗ[ℝ] C(X, ℝ) where
  toFun f := ⟨K μ v f, Kcontinuous μ hv f.continuous⟩
  map_add' f g := by
    ext x
    have cx : Continuous (kernel v x) := (gc hv).rexp.comp (continuous_const.prodMk continuous_id)
    change (∫ y, kernel v x y * (f y + g y) ∂μ) = _
    simp_rw [mul_add]
    exact integral_add (integ (cx.mul f.continuous)) (integ (cx.mul g.continuous))
  map_smul' c f := by
    ext x
    change (∫ y, kernel v x y * (c * f y) ∂μ) = _
    simp_rw [mul_left_comm (kernel v x _) c]
    exact integral_const_mul c (fun y => kernel v x y * f y)

def Tmap (ha : Continuous (Function.uncurry act)) (hv : ∀ i, Continuous (v i))
    (d : C(X, ℝ)) : C(X, ℝ) →ₗ[ℝ] C(X, ℝ) :=
  (mulC d).comp ((Pmap ν ha).comp ((Kmap μ hv).comp ((Pmap ν ha).comp (mulC d))))

theorem Tmap_apply (ha : Continuous (Function.uncurry act)) (hv : ∀ i, Continuous (v i))
    (d f : C(X, ℝ)) (x : X) :
    Tmap μ ν ha hv d f x = transfer μ ν act v d f x := rfl

end Wilson
end
