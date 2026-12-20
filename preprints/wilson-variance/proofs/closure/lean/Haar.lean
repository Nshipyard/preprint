import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace Slice
open Filter Topology MeasureTheory
variable {Ω : Type} [TopologicalSpace Ω]
abbrev Obs (Ω : Type) [TopologicalSpace Ω] := C(Ω, ℝ)
structure Flow (Ω : Type) [TopologicalSpace Ω] where
  rot : ℝ → Ω → Ω
  cont : Continuous (fun p : ℝ × Ω => rot p.1 p.2)
  zero : ∀ x, rot 0 x = x

def Along (r : Flow Ω) (f g : Obs Ω) :=
  ∀ t x, HasDerivAt (fun s => f (r.rot s x)) (g (r.rot t x)) t

variable {r : Flow Ω} {f g h k : Obs Ω}
theorem Along.mul (a : Along r f g) (b : Along r h k) :
    Along r (f*h) (g*h+f*k) := by
  intro t x
  exact (a t x).mul (b t x)

theorem Along.sub (a : Along r f g) (b : Along r h k) :
    Along r (f-h) (g-k) := by
  intro t x
  exact (a t x).sub (b t x)

theorem Along.sum {ι : Type} (s : Finset ι) {f g : ι → Obs Ω}
    (a : ∀ i ∈ s, Along r (f i) (g i)) :
    Along r (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro t x
  simp only [ContinuousMap.sum_apply]
  exact HasDerivAt.fun_sum (fun i hi => a i hi t x)

variable [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
def weight (V : Obs Ω) : Obs Ω := ⟨fun x => Real.exp (V x), V.continuous.rexp⟩
theorem cint (μ : Measure Ω) [IsFiniteMeasure μ] (u : Obs Ω) :
    Integrable u μ := u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def avg (μ : Measure Ω) [IsFiniteMeasure μ] (V : Obs Ω) : Obs Ω →ₗ[ℝ] ℝ where
  toFun u := ∫ x, (u * weight V) x ∂μ
  map_add' u v := by
    simp only [add_mul,ContinuousMap.add_apply]
    exact integral_add (cint μ (u*weight V)) (cint μ (v*weight V))
  map_smul' a u := by
    simp only [smul_mul_assoc, ContinuousMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, integral_const_mul]

def Invariant (μ : Measure Ω) (r : Flow Ω) :=
  ∀ (f : Obs Ω) (t : ℝ), (∫ x, f (r.rot t x) ∂μ) = ∫ x, f x ∂μ

theorem vanishes (μ : Measure Ω) [IsFiniteMeasure μ] (inv : Invariant μ r)
    (D : Along r f g) : (∫ x, g x ∂μ) = 0 := by
  obtain ⟨B,hB⟩ := (isCompact_range g.continuous.norm).bddAbove
  have h (t : ℝ) : Continuous (r.rot t) :=
    r.cont.comp (continuous_const.prodMk continuous_id)
  have T := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := (0 : ℝ)) (F := fun t x => f (r.rot t x))
    (F' := fun t x => g (r.rot t x)) (bound := fun _ => B)
    (univ_mem : Set.univ ∈ 𝓝 (0 : ℝ))
    (Eventually.of_forall fun t => (f.continuous.comp (h t)).aestronglyMeasurable)
    (by simpa only [r.zero] using cint μ f)
    ((g.continuous.comp (h 0)).aestronglyMeasurable)
    (Eventually.of_forall fun x t _ => hB (Set.mem_range_self (r.rot t x)))
    (integrable_const B)
    (Eventually.of_forall fun x t _ => D t x)
  have A := T.2
  simp only [inv f,r.zero] at A
  exact A.unique (hasDerivAt_const _ _)

theorem parts (μ : Measure Ω) [IsFiniteMeasure μ] (inv : Invariant μ r)
    {V B : Obs Ω} (v : Along r V B) (a : Along r f g) :
    avg μ V (g + f*B) = 0 := by
  have w : Along r (weight V) (weight V * B) := by
    intro t x
    exact (v t x).exp
  change (∫ x, ((g + f*B) * weight V) x ∂μ) = 0
  apply vanishes μ inv (f := f * weight V)
  rw [show (g+f*B)*weight V=g*weight V+f*(weight V*B) by ring]
  exact a.mul w
end Slice
namespace Slice
open MeasureTheory
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
theorem monotoneAvg (μ : Measure Ω) [IsFiniteMeasure μ] (V : Obs Ω) :
    Monotone (avg μ V) := by
  intro f g h
  apply integral_mono (cint μ (f * weight V)) (cint μ (g * weight V))
  intro x
  exact mul_le_mul_of_nonneg_right (h x) (Real.exp_pos _).le

variable {ι : Type}
theorem along_score {μ : Measure Ω} [IsFiniteMeasure μ] {V f g B u du : Obs Ω}
    {r : Flow Ω} (inv : Invariant μ r) (v : Along r V B)
    (a : Along r f g) (b : Along r u du) :
    avg μ V (f * (-du-u*B)) = avg μ V (g * u) := by
  have e := parts μ inv v (a.mul b)
  rw [show f*(-du-u*B)=g*u-(g*u+f*du+f*u*B) by ring,map_sub,e,sub_zero]

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem squareCS (L : Obs Ω →ₗ[ℝ] ℝ) (mono : Monotone L) (f g : Obs Ω) :
    L (f*g)^2 ≤ L (f*f) * L (g*g) := by
  have w (x : Obs Ω) : 0 ≤ L (x*x) := by
    rw [← map_zero L]
    exact mono (fun a => mul_self_nonneg (x a))
  have h (a : ℝ) := w (a • f - g)
  have h' (a : ℝ) : 0 ≤ a^2 * L (f*f) - 2*a * L (f*g) + L (g*g) := by
    have q : (a • f - g)*(a • f - g) = a^2 • (f*f) - (2*a) • (f*g) + g*g := by
      ext x
      simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.mul_apply,
        ContinuousMap.smul_apply,smul_eq_mul]
      ring
    specialize h a
    rw [q,map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    exact h
  rcases (w f).eq_or_lt with z|z
  · rw [← z,zero_mul]
    by_contra! hp
    have hn : L (f*g) ≠ 0 := by intro eq; rw [eq] at hp; norm_num at hp
    have d := h' ((L (g*g)+1)/L (f*g))
    rw [← z,mul_zero, mul_assoc 2,div_mul_cancel₀ _ hn] at d
    linarith [w g]
  · have d := h' (L (f*g)/L (f*f))
    field_simp at d
    nlinarith
end Slice
