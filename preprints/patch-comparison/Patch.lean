import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace Patch
theorem criterion (p s n δ k E A H G : ℝ)
    (order : s ≤ p) (orient : H ≤ 4*G)
    (low : k*E ≤ A) (high : A ≤ p*H-(p-s)*G+(n-s+2*δ)*E) :
    (k-(n-s+2*δ))*E ≤ ((3*p+s)/4)*H := by
  nlinarith [mul_nonneg (sub_nonneg.mpr order) (sub_nonneg.mpr orient)]
#print axioms criterion
end Patch
