import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Strip

theorem ratio (x j r s : ℝ) (hx : 0 ≤ x) (hj : 1 ≤ j)
    (hr : 0 ≤ r) (id : (2*j+1)*r=x*s) (pt : s ≤ 2*(1-r)) :
    r ≤ 2*x/(2*x+3) := by
  apply (le_div_iff₀ (show 0 < 2*x+3 by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left pt hx]

theorem tail (z : ℝ) (h : 0 ≤ z) (u : z ≤ 1/2) :
    (1+z)/(1-z)^3 - 1 ≤ 32*z := by
  have p : 0 < 1-z := by linarith
  have q : 1/8 ≤ (1-z)^3 := by
    have e : 1/4 ≤ (1-z)^2 := by nlinarith [sq_nonneg (z-1/2)]
    nlinarith [mul_le_mul_of_nonneg_left e p.le]
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  have a : z^3 ≤ 3*z^2 := by nlinarith [mul_le_mul_of_nonneg_left (show z ≤ 3 by linarith) (sq_nonneg z)]
  nlinarith [mul_le_mul_of_nonneg_left q h]

theorem price (p q K E : ℝ) (hp : |p-1| ≤ K*E) (hq : |q-1| ≤ K*E) :
    |p-q| ≤ 2*K*E := by
  obtain ⟨a,b⟩ := abs_le.mp hp
  obtain ⟨c,d⟩ := abs_le.mp hq
  apply abs_le.mpr
  constructor <;> linarith

theorem rootLoss (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a-b)^2 ≤ |a^2-b^2| := by
  rcases le_total a b with h|h
  · nlinarith [neg_le_abs (a^2-b^2),mul_le_mul_of_nonneg_left h ha]
  · nlinarith [le_abs_self (a^2-b^2),mul_le_mul_of_nonneg_left h hb]

#print axioms ratio
#print axioms tail
#print axioms price
#print axioms rootLoss

theorem fisher (D V W : ℝ) (hd : 0 ≤ D)
    (path : 2*W ≤ D*(V-W)) :
    W ≤ D/(D+2)*V := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).2
  linarith

theorem signedCost (p q m n E : ℝ) (e : 0 ≤ E)
    (c : |p-q| ≤ E*m) (h : 2*m ≤ n) :
    2*|p-q| ≤ E*n := by
  nlinarith [mul_le_mul_of_nonneg_left h e]

#print axioms fisher
#print axioms signedCost
end Strip
