import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Overlap
theorem dot (a b x y : ℝ) (h : a*b+x = a*b+y) : x=y := by linarith

theorem detSign (x y : ℝ) (u : x^2 = 1) (v : y^2 = 1)
    (edge : x*y=1) : x=y := by
  nlinarith [sq_nonneg (x-y)]

theorem forcePlus (a s : ℝ) (h : a ≠ 0) (eq : a=s*a) : s=1 := by
  exact (mul_right_cancel₀ h (show s*a=1*a by linarith))

theorem noFlip (a : ℝ) (h : a ≠ 0) (eq : a= -a) : False := by
  apply h
  linarith

theorem walshPair (a b c d : ℝ) :
    ((a+b)-(c+d))^2 + ((a-b)-(c-d))^2 = 2*((a-c)^2+(b-d)^2) := by ring

theorem second (a b c d e f : ℝ) :
    ((a+b)-2*(c+d)+(e+f))^2 + ((a-b)-2*(c-d)+(e-f))^2 =
    2*((a-2*c+e)^2+(b-2*d+f)^2) := by ring

theorem overlapLoss (D U V J : ℝ) (u : 0 ≤ D-U) (v : 0 ≤ D-V)
    (a : (D-U)^2 ≤ D*J) (b : (D-V)^2 ≤ D*J) :
    (U-V)^2 ≤ D*J := by
  rcases le_total U V with h|h
  · nlinarith [mul_nonneg v (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg u (sub_nonneg.mpr h)]
#print axioms dot
#print axioms detSign
#print axioms forcePlus
#print axioms noFlip
#print axioms walshPair
#print axioms second
#print axioms overlapLoss

theorem projectionCost (a b c d : ℝ)
    (q : c^2 ≤ a*b)
    (p : 0 ≤ d) (r : d^2=a*b) : a+b-2*d ≤ a+b-2*c := by
  by_cases z : c ≤ d
  · linarith
  · nlinarith

theorem sectorPick (a b c d e f g h m : ℝ)
    (s : m ≤ a+b+c+d+e+f+g+h) :
    m/8 ≤ a ∨ m/8 ≤ b ∨ m/8 ≤ c ∨ m/8 ≤ d ∨ m/8 ≤ e ∨
    m/8 ≤ f ∨ m/8 ≤ g ∨ m/8 ≤ h := by
  by_contra! hneg
  rcases hneg with ⟨i,j,k,l,o,p,q,r⟩
  linarith

#print axioms projectionCost
#print axioms sectorPick
end Overlap
