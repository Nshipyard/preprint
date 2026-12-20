import Build
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
noncomputable section
namespace Slice.Lattice
open MeasureTheory Finset Quaternion
abbrev G := Metric.sphere (0 : Q.H) 1
variable {E P A : Type} [Fintype E] [Fintype P] [Fintype A]
abbrev Config (E : Type) := E → G
instance borelG : MeasurableSpace G := borel G
instance borelG_space : BorelSpace G := ⟨rfl⟩

def word (p : Fin 4 → E) (x : Config E) : G :=
    x (p 0) * x (p 1) * (x (p 2))⁻¹ * (x (p 3))⁻¹

omit [Fintype E] in
theorem contWord (p : Fin 4 → E) : Continuous (word p) := by
  unfold word
  fun_prop

def trace (p : Fin 4 → E) : Obs (Config E) :=
  ⟨fun x => ((word p x).val).re, Quaternion.continuous_re.comp
    (continuous_subtype_val.comp (contWord p))⟩

def density (faces : A → Fin 4 → E) (b : ℝ) : Obs (Config E) :=
  b • ∑ a, trace (faces a)

def obs (p : P → Fin 4 → E) (c : P → ℝ) : Obs (Config E) :=
  ∑ i, c i • trace (p i)

def turn (w : ℝ → Config E) (hc : Continuous w) (h0 : w 0 = 1) :
    Flow (Config E) where
  rot t x := w t * x
  cont := (hc.comp continuous_fst).mul continuous_snd
  zero x := by simp [h0]

omit [Fintype E] in
theorem haar (μ : Measure (Config E)) [μ.IsHaarMeasure]
    (w : ℝ → Config E) (hc : Continuous w) (h0 : w 0 = 1) :
    Invariant μ (turn w hc h0) := by
  intro f t
  exact integral_mul_left_eq_self f (w t)

theorem ns_one (x : G) : Q.ns x.val = 1 := by
  have z : ‖x.val‖ = 1 := by simp
  have e := normSq_eq_norm_mul_self x.val
  rw [z,normSq_def'] at e
  unfold Q.ns
  nlinarith
def whole (E : Type) [Fintype E] : TopologicalSpace.PositiveCompacts (Config E) :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
def base (E : Type) [Fintype E] : Measure (Config E) := Measure.haarMeasure (whole E)
instance : IsProbabilityMeasure (base E) := ⟨Measure.haarMeasure_self (K₀ := whole E)⟩
instance : (base E).IsHaarMeasure := by unfold base; infer_instance

def wilsonLoss (faces : A → Fin 4 → E) (p : P → Fin 4 → E)
    (b : ℝ) (c : P → ℝ) := reading (base E) (density faces b) (obs p c)
theorem normSq_iff (x : Q.H) (q : Q.ns x = 1) : x ∈ G := by
  have t := normSq_eq_norm_mul_self x
  rw [normSq_def'] at t
  unfold Q.ns at q
  rw [Metric.mem_sphere,dist_zero_right]
  nlinarith [norm_nonneg x]

def rotate (a : Q.H) (ha : a.re = 0) (hu : Q.ns a = 1) (s : ℝ) : G :=
  ⟨Q.spin a s, normSq_iff _ (by
    simp [Q.ns,Q.spin,ha]
    simp [Q.ns,ha] at hu
    nlinarith [Real.sin_sq_add_cos_sq s,congrArg (fun y => (Real.sin s)^2*y) hu])⟩

open scoped Classical
def axis (e : E) (a : Q.H) (ha : a.re = 0) (hu : Q.ns a = 1) (s : ℝ) :
    Config E := fun i => if i = e then rotate a ha hu s else 1
omit [Fintype E] in
theorem axisCont (e : E) (a : Q.H) (ha : a.re = 0) (hu : Q.ns a = 1) :
    Continuous (axis e a ha hu) := by
  apply continuous_pi
  intro i
  by_cases h : i=e
  · simp only [axis,h,if_true]
    exact (show Continuous (Q.spin a) by unfold Q.spin; fun_prop).subtype_mk _
  simp [axis,h]
  exact continuous_const
omit [Fintype E] in
theorem axisZero (e : E) (a : Q.H) (ha : a.re = 0) (hu : Q.ns a = 1) :
    axis e a ha hu 0 = 1 := by
  funext i
  by_cases h : i=e
  · simp only [axis,h,if_true,Pi.one_apply]
    apply Subtype.ext
    change Q.spin a 0 = 1
    simp [Q.spin]
  simp [axis,h]
end Slice.Lattice
