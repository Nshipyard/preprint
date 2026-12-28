import Gauge
open MeasureTheory Measure
noncomputable section
namespace Wilson
variable {X I : Type*} [Fintype I] [TopologicalSpace X] [CompactSpace X]
  [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

def kernel (v : I → X → ℝ) (x y : X) := Real.exp (gram v (x,y))
def K (v : I → X → ℝ) (f : X → ℝ) (x : X) := ∫ y, kernel v x y * f y ∂μ
def pair (f g : X → ℝ) := ∫ x, f x * g x ∂μ

omit [T2Space X] in
theorem Kpositive {v : I → X → ℝ} (hv : ∀ i, Continuous (v i))
    (f : X → ℝ) (hf : Continuous f) : 0 ≤ pair μ f (K μ v f) := by
  have h := positive μ hv f hf
  rw [integral_prod (fun p => paired f p * Real.exp (gram v p)) (integ ((pc hf).mul (gc hv).rexp))] at h
  unfold pair K
  simp_rw [← integral_const_mul]
  convert h using 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [paired, kernel]
  ring

theorem Kcontinuous {v : I → X → ℝ} (hv : ∀ i, Continuous (v i))
    {f : X → ℝ} (hf : Continuous f) : Continuous (K μ v f) := by
  have h : Continuous (Function.uncurry (fun x y => kernel v x y * f y)) :=
    (gc hv).rexp.mul (hf.comp continuous_snd)
  change Continuous (fun x => ∫ y, kernel v x y * f y ∂μ)
  simpa only [MeasureTheory.setIntegral_univ] using (continuous_parametric_integral_of_continuous (μ := μ) h isCompact_univ)

variable {H : Type*} [TopologicalSpace H] [MeasurableSpace H]
  [BorelSpace H] [CompactSpace H]
  (ν : Measure H) [IsProbabilityMeasure ν] (act : H → X → X)

def dress (d f : X → ℝ) := project ν act (fun x => d x * f x)
def transfer (v : I → X → ℝ) (d f : X → ℝ) (x : X) :=
  d x * project ν act (K μ v (dress ν act d f)) x

theorem transfer_cont {v : I → X → ℝ} (hv : ∀ i, Continuous (v i))
    (ha : Continuous (Function.uncurry act)) {d f : X → ℝ}
    (hd : Continuous d) (hf : Continuous f) :
    Continuous (transfer μ ν act v d f) :=
  hd.mul (contP ν act ha (Kcontinuous μ hv (contP ν act ha (hd.mul hf))))

theorem transfer_positive {v : I → X → ℝ} (hv : ∀ i, Continuous (v i))
    (ha : Continuous (Function.uncurry act)) {d f : X → ℝ}
    (hd : Continuous d) (hf : Continuous f)
    (adj : ∀ a b : X → ℝ, Continuous a → Continuous b →
      pair μ a (project ν act b) = pair μ (project ν act a) b) :
    0 ≤ pair μ f (transfer μ ν act v d f) := by
  have hc := contP ν act ha (hd.mul hf)
  have h := Kpositive μ hv _ hc
  rw [← adj _ _ (hd.mul hf) (Kcontinuous μ hv hc)] at h
  convert h using 1
  unfold pair
  apply integral_congr_ae
  apply ae_of_all
  intro x
  unfold transfer dress
  change f x * (d x * project ν act (K μ v (project ν act (d*f))) x) = d x * f x * project ν act (K μ v (project ν act (d*f))) x
  ring

end Wilson
end
