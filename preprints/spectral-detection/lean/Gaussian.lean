import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open MeasureTheory Real Set
noncomputable section
namespace Detection

def gfun (b x : ℝ) := exp (-(x^2)-(b/x)^2)

/-- Inversion pairs the two terms in the Jacobian of x ↦ x-b/x. -/
theorem reciprocal_gaussian {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0:ℝ), gfun b x = √π / 2 * exp (-2*b) := by
  let S := Ioi (0:ℝ)
  let i := fun x : ℝ => b/x
  let f := fun x : ℝ => x - b/x
  have hi (x) (hx : x ∈ S) : HasDerivAt i (-(b/x^2)) x := by
    simpa [i,neg_div] using! (hasDerivAt_const x b).div (hasDerivAt_id' x) (ne_of_gt hx)
  have inv (x) (hx : x ∈ S) : i (i x) = x := by
    unfold i
    have hp : 0 < x := hx
    field_simp
  have hiS (x) (hx : x ∈ S) : i x ∈ S := div_pos hb hx
  have him : i '' S = S := by
    exact Subset.antisymm (image_subset_iff.mpr hiS)
      (fun x hx => ⟨i x,hiS x hx,inv x hx⟩)
  have hinj : InjOn i S := fun x hx y hy eq => by rw [← inv x hx,eq,inv y hy]
  have hf (x) (hx : x ∈ S) : HasDerivWithinAt f (1+b/x^2) S x := by
    simpa only [sub_neg_eq_add] using! ((hasDerivAt_id' x).sub (hi x hx)).hasDerivWithinAt (s := S)
  have hj : InjOn f S := by
    intro x hx y hy eq
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    unfold f at eq
    field_simp at eq
    apply (mul_right_inj' (show x*y+b ≠ 0 by positivity)).mp
    linarith
  have onto : f '' S = univ := by
    apply eq_univ_of_forall
    intro y
    let d := √(y^2+4*b)
    have d2 : d^2 = y^2+4*b := Real.sq_sqrt (by positivity)
    have dd : 0 ≤ d := Real.sqrt_nonneg _
    have hp : 0 < (y+d)/2 := by nlinarith
    refine ⟨(y+d)/2,hp,?_⟩
    unfold f
    have hy : 0 < y+d := by linarith
    field_simp
    linarith
  have hI : IntegrableOn (gfun b) S := by
    have hg : Integrable (fun x : ℝ => exp (-(1:ℝ)*x^2)) := by
      by_contra hn
      have H := integral_gaussian (1:ℝ)
      rw [integral_undef hn] at H
      exact (ne_of_gt (show 0 < √(π/1) by positivity)) H.symm
    apply hg.integrableOn.mono' (by unfold gfun; fun_prop)
    filter_upwards with x
    unfold gfun
    rw [Real.norm_of_nonneg (exp_pos _).le,Real.exp_le_exp]
    nlinarith [sq_nonneg (b/x)]
  have swap := integral_image_eq_integral_abs_deriv_smul (f := i)
    (f' := fun x => -(b/x^2)) measurableSet_Ioi
    (fun x hx => (hi x hx).hasDerivWithinAt) hinj (gfun b)
  rw [him] at swap
  have hjI := (integrableOn_image_iff_integrableOn_abs_deriv_smul (f := i)
    (f' := fun x => -(b/x^2)) measurableSet_Ioi
    (fun x hx => (hi x hx).hasDerivWithinAt) hinj (gfun b)).mp (him.symm ▸ hI)
  have main := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf hj
    (fun z => exp (-1*z^2))
  rw [onto,setIntegral_univ,integral_gaussian,div_one] at main
  have eq : √π = exp (2*b) * ((∫ x in S, gfun b x) +
      ∫ x in S, |-(b/x^2)| • gfun b (i x)) := by
    rw [main,← integral_add hI hjI, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have xp : 0 < x := hx
    have symm : gfun b (i x) = gfun b x := by
      change exp (-(i x)^2-(i (i x))^2) = exp (-x^2-(i x)^2)
      rw [inv x hx]; congr 1; ring
    have ge : exp (-1*f x^2) = exp (2*b) * gfun b x := by
      unfold f gfun
      rw [← exp_add]; congr 1
      field_simp
      ring
    dsimp only
    rw [symm,ge,abs_of_pos (by positivity : 0 < 1+b/x^2),abs_neg,
      abs_of_pos (by positivity : 0 < b/x^2),smul_eq_mul,smul_eq_mul]
    ring
  rw [← swap] at eq
  change (∫ x in S, gfun b x) = _
  rw [eq, show -2*b = -(2*b) by ring,exp_neg]
  field_simp
  ring

theorem power_transform {t : ℝ} (ht : 0 < t) :
    (1:ℝ)/24 * (∫ x in Ioi (0:ℝ), x^4 * exp (-t*x)) = t^(-5:ℤ) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<5) ht
  rw [show (5:ℝ)-1=(4:ℕ) by norm_num, show (5:ℝ) = ((4:ℕ):ℝ)+1 by norm_num,
    Real.Gamma_nat_eq_factorial] at h
  norm_num [Real.rpow_natCast_mul,Real.rpow_natCast,← neg_mul] at h
  rw [h]
  norm_num
  ring_nf
  exact inv_pow t 5

theorem levy_transform {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    c/(2*√π) * (∫ E : ℝ in Ioi 0, E^((-3:ℝ)/2) * exp (-(c^2)/(4*E)-t*E)) =
      exp (-c*√t) := by
  let a := c/2
  let b := a * √t
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  let f := fun E : ℝ => E^((-3:ℝ)/2) * exp (-(c^2)/(4*E)-t*E)
  have h : (∫ E in Ioi (0:ℝ), f E) = 2 * ∫ x in Ioi (0:ℝ), gfun b (a*x) := by
    rw [← integral_comp_rpow_Ioi f (by norm_num : (-2:ℝ) ≠ 0), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hp : 0 < x := hx
    have h1 : (x^(-2:ℝ))^((-3:ℝ)/2) = x^3 := by
      rw [← Real.rpow_mul hp.le,show (-2:ℝ)*(-3/2)=((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    have h2 : x^(-2:ℝ) = (x^2)⁻¹ := by rw [Real.rpow_neg hp.le, Real.rpow_two]
    have h3 : x^((-2:ℝ)-1) = (x^3)⁻¹ := by
      rw [show (-2:ℝ)-1 = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg hp.le,Real.rpow_natCast]
    dsimp only [f,gfun]
    rw [smul_eq_mul,h1,h2,h3,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have he : -(c^2)/(4*(x^2)⁻¹)-t*(x^2)⁻¹ = -(a*x)^2-(b/(a*x))^2 := by
      unfold b a
      field_simp
      nlinarith [congrArg (fun y => y*(c^2)) (Real.sq_sqrt ht.le),Real.sq_sqrt ht.le]
    rw [he]
    field_simp
  change c/(2*√π) * (∫ E in Ioi (0:ℝ), f E) = _
  rw [h,integral_comp_mul_left_Ioi (gfun b) 0 ha, mul_zero,
    reciprocal_gaussian hb,smul_eq_mul,show -2*b = -c*√t by unfold b a;ring]
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  unfold a
  field_simp
#print axioms reciprocal_gaussian
#print axioms levy_transform
#print axioms power_transform
end Detection
