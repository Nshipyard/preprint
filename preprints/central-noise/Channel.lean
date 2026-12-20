import Noise
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.GCongr

namespace Noise
open MeasureTheory

noncomputable def channel (x : ℝ) := (15*x-10*x^3+3*x^5)/8

theorem ceiling (x : ℝ) (hx : x ≤ 1) : channel x ≤ 1 := by
  have a : 0 ≤ (1-x)^3 := pow_nonneg (by linarith) _
  have b : 0 ≤ 3*x^2+9*x+8 := by nlinarith [sq_nonneg (2*x+3)]
  unfold channel
  linarith only [show 0 ≤ (1-x)^3*(3*x^2+9*x+8) from mul_nonneg a b]

theorem channelBound (x : ℝ) (hx : |x| ≤ 1) : |channel x| ≤ 1 := by
  obtain ⟨a,b⟩ := abs_le.mp hx
  have z : channel (-x) = -channel x := by unfold channel; ring
  have t := ceiling (-x) (by linarith)
  rw [z] at t
  exact abs_le.mpr ⟨by linarith, ceiling x b⟩

theorem weightPositive (x s α : ℝ) (hx : |x| ≤ 1) (hs : s^2 = 1)
    (ha : |α| < 1) : 0 < 1 + α*s*channel x := by
  have u : |s| = 1 := by nlinarith [sq_abs s, abs_nonneg s]
  have k : |α*s*channel x| < 1 := by
    rw [abs_mul, abs_mul, u, mul_one]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (channelBound x hx)) ha
  linarith [(abs_lt.mp k).1]

/-- A disjoint pair uses independent noise blocks conditional on the input.
The single-block mean law is an explicit assumption. -/
theorem productCovariance {Ω U V : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] (μ : Measure Ω) (ν : Measure U) (ξ : Measure V)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (f : Ω → U → ℝ) (g : Ω → V → ℝ) (a b : Ω → ℝ) (r : ℝ)
    (hf : ∀ᵐ x ∂μ, ∫ u, f x u ∂ν = r^4*a x)
    (hg : ∀ᵐ x ∂μ, ∫ v, g x v ∂ξ = r^4*b x) :
    (∫ x, ∫ z, f x z.1 * g x z.2 ∂ν.prod ξ ∂μ) -
      (∫ x, ∫ u, f x u ∂ν ∂μ) * (∫ x, ∫ v, g x v ∂ξ ∂μ) =
    r^8*((∫ x, a x * b x ∂μ) - (∫ x, a x ∂μ)*(∫ x, b x ∂μ)) := by
  have he : (fun x => ∫ z, f x z.1 * g x z.2 ∂ν.prod ξ) =ᵐ[μ]
      fun x => r^8*(a x*b x) := by
    filter_upwards [hf,hg] with x h k
    rw [integral_prod_mul, h, k]
    ring
  rw [integral_congr_ae he, integral_congr_ae hf, integral_congr_ae hg,
      integral_const_mul, integral_const_mul, integral_const_mul]
  ring

/-- Integrate a single hidden-spin edge exactly from the five moments
of its symmetric base law. -/
theorem edgeMoments (μ : Measure ℝ) [IsProbabilityMeasure μ] (α s u t c v : ℝ)
    (hα : α^2*v=t) (hs : s^2=1) (hu : u^2=1) (ht : 0<t) (ht' : t<1)
    (i₁ : Integrable channel μ) (i₂ : Integrable (fun x => channel x ^ 2) μ)
    (i₃ : Integrable (fun x => x) μ) (i₄ : Integrable (fun x => x*channel x) μ)
    (i₅ : Integrable (fun x => x*channel x^2) μ)
    (m₁ : ∫ x, channel x ∂μ = 0) (m₂ : ∫ x, channel x^2 ∂μ = v)
    (m₃ : ∫ x, x ∂μ = 0) (m₄ : ∫ x, x*channel x ∂μ = c)
    (m₅ : ∫ x, x*channel x^2 ∂μ = 0) :
    let w := fun x => (1+α*s*channel x)*(1+α*u*channel x)
    (∫ x, w x ∂μ) = 1+t*s*u ∧
    (∫ x, x*w x ∂μ)/(∫ x, w x ∂μ) = α*c*(s+u)/(1+t) := by
  intro w
  have hw : (∫ x, w x ∂μ) = 1+t*s*u := by
    have eq : w = fun x => 1 + (α*(s+u))*channel x + (α^2*s*u)*channel x^2 := by
      funext x; unfold w; ring
    have isum : Integrable (fun x => 1 + (α*(s+u))*channel x) μ :=
      (integrable_const (1:ℝ)).add (i₁.const_mul _)
    rw [eq, integral_add isum (i₂.const_mul _),
        integral_add (integrable_const _) (i₁.const_mul _), integral_const_mul,
        integral_const_mul, m₁, m₂, integral_const]
    simp
    rw [← hα]
    ring
  refine ⟨hw, ?_⟩
  have eq : (fun x => x*w x) = fun x =>
      x + (α*(s+u))*(x*channel x) + (α^2*s*u)*(x*channel x^2) := by
    funext x; unfold w; ring
  have isum : Integrable (fun x => x + (α*(s+u))*(x*channel x)) μ := i₃.add (i₄.const_mul _)
  rw [eq, hw, integral_add isum (i₅.const_mul _),
    integral_add i₃ (i₄.const_mul _), integral_const_mul, integral_const_mul, m₃, m₄, m₅,
    show 0+α*(s+u)*c+α^2*s*u*0 = α*c*(s+u) by ring]
  exact conditional s u t (α*c) hs hu ht ht'

#print axioms channelBound
#print axioms weightPositive
#print axioms productCovariance
#print axioms edgeMoments
end Noise
