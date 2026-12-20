import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace Noise

theorem variance : ((225:ℝ)/4-300/8+190*5/64-60*14/256+9*42/1024)/64 =
    15709/32768 := by norm_num
theorem mixed : ((15:ℝ)/4-10/8+3*5/64)/8 = 175/512 := by norm_num

theorem feasible (t : ℝ) (ht : 0 < t) (h : t^2+2*t=1) :
    t < 15709/32768 := by
  by_contra! hn
  nlinarith

theorem conditional (s r t c : ℝ) (hs : s^2=1) (hr : r^2=1) (ht : 0 < t) (hu : t < 1) :
    c*(s+r)/(1+t*s*r) = c*(s+r)/(1+t) := by
  have z : (s*r)^2=1 := by rw [mul_pow, hs, hr, one_mul]
  have b : -1 ≤ s*r := by nlinarith
  have k : 0 < 1+t*s*r := by nlinarith
  have l : 0 < 1+t := by linarith
  apply (div_eq_div_iff k.ne' l.ne').2
  have y : (s+r)*(s*r) = s+r := by
    linear_combination r*hs + s*hr
  linear_combination -c*t*y

theorem attenuation (r a b u : ℝ) :
    r^8*u - (r^4*a)*(r^4*b) = r^8*(u-a*b) := by ring

theorem lower (x y z w a r k : ℝ) (h : k ≤ x) (i : k ≤ y)
    (j : 0 ≤ z) (l : 0 ≤ w) :
    r^8*a^2*(2*k) ≤ r^8*a^2*(x+y+z+w) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

#print axioms variance
#print axioms mixed
#print axioms feasible
#print axioms conditional
#print axioms attenuation
#print axioms lower
end Noise
