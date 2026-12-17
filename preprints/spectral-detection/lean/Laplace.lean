import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Positive Laplace measures, with no finite total mass requirement. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace Detection

def kernel (t x : ℝ) := Real.exp (-t*x)
def Ctime (ν : Measure ℝ) (t : ℝ) := ∫ x, kernel t x ∂ν
def edge (ν : Measure ℝ) := sInf ν.support
def rate (C : ℝ → ℝ) (t : ℝ) := -Real.log (C t)/t
def slope (C : ℝ → ℝ) (t : ℝ) := Real.log (C t/C (2*t))/Real.log 2
def lossK (C : ℝ → ℝ) (t : ℝ) := 2 * slope C t - slope C (2*t)
def mass (C : ℝ → ℝ) (t : ℝ) := Real.log 2/t * slope C t

structure Spectrum (ν : Measure ℝ) : Prop where
  nz : ν ≠ 0
  lower : BddBelow ν.support
  finite : ∀ t : ℝ, 0 < t → Integrable (kernel t) ν

variable {ν : Measure ℝ} (h : Spectrum ν) {t : ℝ}
include h
theorem time_pos (ht : 0 < t) : 0 < Ctime ν t := by
  apply (integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => (Real.exp_pos (-t*x)).le) (h.finite t ht)).mpr
  have hs : Function.support (kernel t) = univ := by
    ext x
    simp [Function.mem_support,kernel]
  change 0 < ν (Function.support (kernel t))
  rw [hs]
  exact Measure.measure_univ_pos.mpr h.nz

theorem edge_limit : Tendsto (rate (Ctime ν)) atTop (𝓝 (edge ν)) := by
  let m := edge ν
  have hm : m ∈ ν.support := Measure.isClosed_support.csInf_mem
    (Measure.nonempty_support h.nz) h.lower
  have h1 := h.finite 1 one_pos
  have hc := time_pos h one_pos
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have ht : Tendsto (fun t : ℝ => (Real.log (Ctime ν 1)+m)/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_gt_atTop (1:ℝ),
      ht.eventually (gt_mem_nhds (sub_pos.mpr hb))] with t ht1 ht2
    have ht0 := one_pos.trans ht1
    have hu : Ctime ν t ≤ Real.exp (m-t*m) * Ctime ν 1 := by
      unfold Ctime
      rw [← integral_const_mul]
      apply integral_mono_ae (h.finite t ht0) (h1.const_mul _)
      filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
      have hl : m ≤ x := csInf_le h.lower hx
      unfold kernel
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    have hu' := Real.log_le_log (time_pos h ht0) hu
    rw [Real.log_mul (Real.exp_pos _).ne' hc.ne', Real.log_exp] at hu'
    change (Real.log (Ctime ν 1)+m)/t < m-b at ht2
    rw [div_lt_iff₀ ht0] at ht2
    unfold rate
    rw [lt_div_iff₀ ht0]
    linarith
  · intro b hb
    obtain ⟨d,hd,hdb⟩ := exists_between hb
    let f := (Iio d).indicator (kernel 1)
    have fi : Integrable f ν := h1.indicator measurableSet_Iio
    let A := ∫ x, f x ∂ν
    have ha : 0 < A := by
      have hn : 0 ≤ᵐ[ν] f := Filter.Eventually.of_forall fun x => by
        change 0 ≤ f x
        exact indicator_nonneg (fun y _ => (Real.exp_pos _).le) x
      apply (integral_pos_iff_support_of_nonneg_ae hn fi).mpr
      have hp := (Measure.mem_support_iff_forall m).mp hm (Iio d) (gt_mem_nhds hd)
      apply lt_of_lt_of_le hp
      apply measure_mono
      intro x hx
      simp [Function.mem_support, f, kernel, show x < d from hx]
    have ht : Tendsto (fun t : ℝ => (-Real.log A-d)/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_gt_atTop (1:ℝ),
      ht.eventually (gt_mem_nhds (sub_pos.mpr hdb))] with t ht1 ht2
    have ht0 := one_pos.trans ht1
    have hl : Real.exp (d-t*d) * A ≤ Ctime ν t := by
      unfold A Ctime
      rw [← integral_const_mul]
      apply integral_mono (fi.const_mul _) (h.finite t ht0)
      intro x
      simp only [f,kernel]
      by_cases hx : x ∈ Iio d
      · rw [indicator_of_mem hx, kernel, ← Real.exp_add, Real.exp_le_exp]
        change x < d at hx
        nlinarith
      · rw [indicator_of_notMem hx,mul_zero]
        exact (Real.exp_pos _).le
    have hl' := Real.log_le_log (mul_pos (Real.exp_pos _) ha) hl
    rw [Real.log_mul (Real.exp_pos _).ne' ha.ne',Real.log_exp] at hl'
    change (-Real.log A-d)/t < b-d at ht2
    rw [div_lt_iff₀ ht0] at ht2
    unfold rate
    rw [div_lt_iff₀ ht0]
    linarith

theorem cubic (ht : 0 < t) :
    Ctime ν (2*t)^3 ≤ Ctime ν t ^ 2 * Ctime ν (2*(2*t)) := by
  let a := Ctime ν (2*t) / Ctime ν t
  have hc := time_pos h ht
  have ha : 0 ≤ a := (div_pos (time_pos h (by positivity : 0 < 2*t)) hc).le
  have hh : 3*a^2*Ctime ν (2*t) ≤ Ctime ν (2*(2*t)) + 2*a^3*Ctime ν t := by
    unfold Ctime
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      (h.finite _ (by positivity)) ((h.finite t ht).const_mul _)]
    apply integral_mono ((h.finite _ (by positivity)).const_mul _)
      ((h.finite _ (by positivity)).add ((h.finite t ht).const_mul _))
    intro x
    let q := kernel t x
    have hq : 0 ≤ q := (Real.exp_pos _).le
    have e (z : ℝ) : kernel (2*z) x = kernel z x ^ 2 := by
      unfold kernel
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    change 3*a^2*kernel (2*t) x ≤ kernel (2*(2*t)) x + 2*a^3*kernel t x
    rw [e (2*t), e t]
    change 3*a^2*q^2 ≤ (q^2)^2 + 2*a^3*q
    nlinarith [mul_nonneg (mul_nonneg hq (show 0 ≤ q+2*a by linarith)) (sq_nonneg (q-a))]
  unfold a at hh
  field_simp at hh
  rw [show (2:ℝ)^2*t=2*(2*t) by ring] at hh
  linarith

theorem mass_limit : Tendsto (mass (Ctime ν)) atTop (𝓝 (edge ν)) := by
  have H := edge_limit h
  have ht : Tendsto (fun t : ℝ => 2*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hv := ((H.comp ht).const_mul 2).sub H
  rw [show 2*edge ν-edge ν = edge ν by ring] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht0
  simp only [Function.comp_apply,rate,mass,slope]
  rw [Real.log_div (time_pos h ht0).ne' (time_pos h (by positivity : 0 < 2*t)).ne']
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  ring

theorem loss_nonneg (ht : 0 < t) : 0 ≤ lossK (Ctime ν) t := by
  have h1 := time_pos h ht
  have h2 := time_pos h (by positivity : 0 < 2*t)
  have h4 := time_pos h (by positivity : 0 < 2*(2*t))
  have hc := Real.log_le_log (pow_pos h2 3) (cubic h ht)
  rw [Real.log_mul (pow_pos h1 2).ne' h4.ne',Real.log_pow,Real.log_pow] at hc
  norm_num at hc
  unfold lossK slope
  rw [Real.log_div h1.ne' h2.ne',Real.log_div h2.ne' h4.ne']
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  rw [show (2:ℝ)^2*t=2*(2*t) by ring]
  linarith
#print axioms edge_limit
#print axioms mass_limit
#print axioms loss_nonneg
end Detection
