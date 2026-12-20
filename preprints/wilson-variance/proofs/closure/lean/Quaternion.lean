import Certificate
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
noncomputable section
namespace Slice.Q
open Quaternion
abbrev H := Quaternion ℝ
def ns (x : H) : ℝ := x.re^2+x.imI^2+x.imJ^2+x.imK^2
theorem prod (x y : H) : ns (x*y) = ns x * ns y := by
  simp [ns,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  ring
theorem reverse (x : H) : ns (star x) = ns x := by simp [ns]
theorem cycle (x y : H) : (x*y).re = (y*x).re := by simp [Quaternion.re_mul]; ring

def i : H := ⟨0,1,0,0⟩
def j : H := ⟨0,0,1,0⟩
def k : H := ⟨0,0,0,1⟩
def triple (F : H → ℝ) := F i ^ 2 + F j ^ 2 + F k ^ 2
theorem frame (x : H) : triple (fun a => (a*x).re) = ns x - x.re ^ 2 := by
  simp [ns,triple,i,j,k,Quaternion.re_mul]
  ring

/-- Cyclically move each insertion to its place before the next product.
    x and y are the intervening oriented path segments. -/
def total (f : H → ℝ) := f i + f j + f k
def cross (x y : H) := total (fun b => triple (fun a => (a*(x*b*y)).re))
theorem mixed (x y : H) (hx : ns x=1) (hy : ns y=1) :
    cross x y = 2+(x*y).re^2 := by
  have h (b : H) (hb : ns b=1) :
      triple (fun a => (a*(x*b*y)).re) = 1 - (b*(y*x)).re^2 := by
    rw [frame,prod,prod,hx,hb,hy]
    rw [show (x*b*y).re = (b*(y*x)).re by rw [mul_assoc,cycle x,mul_assoc]]
    ring
  have hi : ns i = 1 := by norm_num [ns,i]
  have hj : ns j = 1 := by norm_num [ns,j]
  have hk : ns k = 1 := by norm_num [ns,k]
  -- The outer operation must be a sum of row energies, not their squares.
  have z := frame (y*x)
  rw [prod,hx,hy,cycle y x] at z
  unfold triple at z
  unfold cross total
  simp only [h i hi,h j hj,h k hk]
  linarith
end Slice.Q
namespace Slice.Q
open Quaternion
def spin (a : H) (t : ℝ) : H := Real.cos t • (1 : H) + Real.sin t • a
theorem rotating (a x : H) (t : ℝ) :
    ((spin a t)*x).re = Real.cos t * x.re + Real.sin t * (a*x).re := by
  simp [spin,add_mul]
  ring
theorem deriv (a x : H) (ha : a*a = -1) (t : ℝ) :
    HasDerivAt (fun s => ((spin a s)*x).re) (a*((spin a t)*x)).re t := by
  have L (c : ℝ) (v w : H) : (c • v)*w=c • (v*w) := by ext <;> simp <;> ring
  have R (c : ℝ) (v w : H) : v*(c • w)=c • (v*w) := by ext <;> simp <;> ring
  have eq : a*(spin a t*x)=Real.cos t • (a*x) - Real.sin t • x := by
    rw [spin,add_mul,L,L,one_mul,mul_add,
      R,R,← mul_assoc,ha]
    ext <;> simp <;> ring
  have d := ((Real.hasDerivAt_cos t).mul_const x.re).add
    ((Real.hasDerivAt_sin t).mul_const (a*x).re)
  rw [eq]
  simp only [rotating,Quaternion.re_sub, Quaternion.re_smul,smul_eq_mul]
  rw [show Real.cos t * (a*x).re - Real.sin t * x.re =
    - Real.sin t * x.re + Real.cos t * (a*x).re by ring]
  exact d
theorem invariantDot (x y : H) :
    x.re*y.re + (i*x).re*(i*y).re + (j*x).re*(j*y).re + (k*x).re*(k*y).re =
    (ns (x+y)-ns x-ns y)/2 := by
  simp [ns,i,j,k,Quaternion.re_mul]
  ring
theorem frameDot (a x y : H) (ha : ns a = 1) :
    (ns (a*x+a*y)-ns (a*x)-ns (a*y))/2=(ns (x+y)-ns x-ns y)/2 := by
  rw [← mul_add,prod,prod,prod,ha]
  ring
end Slice.Q
