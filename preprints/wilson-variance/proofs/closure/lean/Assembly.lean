import Bound
noncomputable section
namespace Slice
open MeasureTheory Finset
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable {I K : Type} [Fintype I] [Fintype K]
variable {r : I → Flow Ω} {V f : Obs Ω} {B : I → Obs Ω}
variable {R : I → K → Flow Ω} {P : I → K → Obs Ω}
theorem raw (μ : Measure Ω) [IsFiniteMeasure μ]
    (J : Jet r V B f) (T : ∀ i, Jet (R i) V (P i) (J.g i))
    (inv : ∀ i, Invariant μ (r i)) (v : ∀ i, Along (r i) V (B i))
    (inv' : ∀ i k, Invariant μ (R i k)) (v' : ∀ i k, Along (R i k) V (P i k))
    (b M : ℝ) (hb : 0 ≤ b)
    (e : 8*M ≤ ∑ i, avg μ V (T i).energy)
    (a : (∑ i, (avg μ V (T i).diagonal + avg μ V (T i).mixedSq)) ≤ 12*M)
    (c : (∑ i, avg μ V (T i).curvature) ≤ 6*b*∑ i, avg μ V (T i).energy)
    (diag : avg μ V J.diagonal + avg μ V J.mixedSq + 3*avg μ V J.energy ≤ 84*M)
    (force : avg μ V J.curvature ≤ 19*b*avg μ V J.energy) :
    8*M ≤ (7/2+6*b)*(143/4+82*b)*avg μ V (f*f) := by
  have h := Slice.inner μ T b M inv' v' e a c hb
  have d : 0 ≤ avg μ V (f*f) := by
    rw [← (avg μ V).map_zero]
    exact monotoneAvg μ V (fun x => mul_self_nonneg (f x))
  have t := J.estimate μ inv v (19*b) (84*M - 3*avg μ V J.energy) (by linarith) force
  unfold Jet.energy at *
  rw [map_sum] at t
  apply sharpen _ _ _ (∑ i, avg μ V (J.g i * J.g i)) hb d h
  convert t using 2
  ring

/-- The total coefficient mass counts both signed copies. -/
def reading (μ : Measure Ω) [IsFiniteMeasure μ] (V f : Obs Ω) :=
  avg μ V (f*f) / (2*avg μ V 1)

theorem loss (μ : Measure Ω) [IsFiniteMeasure μ] (V f : Obs Ω)
    (b m : ℝ) (hb : 0 ≤ b) (hz : 0 < avg μ V 1)
    (bound : 8*(2*m*avg μ V 1) ≤ (7/2+6*b)*(143/4+82*b)*avg μ V (f*f)) :
    8*m / ((4+6*b)*(44+83*b)) ≤ reading μ V f ∧
    8*m / ((7/2+6*b)*(143/4+82*b)) ≤ reading μ V f := by
  have d : 0 ≤ avg μ V (f*f) := by
    rw [← (avg μ V).map_zero]
    exact monotoneAvg μ V (fun x => mul_self_nonneg (f x))
  have t : 8*m ≤ (7/2+6*b)*(143/4+82*b)*reading μ V f := by
    unfold reading
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  exact ⟨compare _ _ _ hb (div_nonneg d (by positivity)) t,
     (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm (reading μ V f)]; exact t)⟩

theorem partition (μ : Measure Ω) [IsProbabilityMeasure μ] (V : Obs Ω) :
    0 < avg μ V 1 := by
  change 0 < ∫ x, ((1 : Obs Ω)*weight V) x ∂μ
  rw [one_mul]
  change 0 < ∫ x, Real.exp (V x) ∂μ
  rw [integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos (V x)).le)
    (cint μ (weight V))]
  have e : Function.support (fun x => Real.exp (V x)) = Set.univ := by
    ext x; simp [Function.mem_support,Real.exp_ne_zero]
  rw [e,measure_univ]; exact zero_lt_one

theorem complexLoss (b m s t d h : ℝ) (hm : m=s+t)
    (x : 8*s/((4+6*b)*(44+83*b)) ≤ d)
    (y : 8*t/((4+6*b)*(44+83*b)) ≤ h) :
    8*m/((4+6*b)*(44+83*b)) ≤ d+h := by
  rw [hm,mul_add,add_div]
  exact add_le_add x y
theorem fixedWindow {ι : Type} {l : Filter ι} [l.NeBot] {d : ι → ℝ} {x c : ℝ}
    (conv : Filter.Tendsto d l (nhds x)) (h : ∀ i, c ≤ d i) : c ≤ x :=
  ge_of_tendsto conv (Filter.Eventually.of_forall h)
end Slice
