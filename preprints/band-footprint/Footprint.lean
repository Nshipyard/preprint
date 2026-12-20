import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace Footprint
-- p and q are masses of a set under two probability measures.
theorem event (p q a b ε : ℝ) (inside : |q-p| ≤ a)
    (outside : |(1-q)-(1-p)| ≤ b) (total : a+b ≤ ε) :
    |q-p| ≤ ε/2 := by
  rw [abs_le] at inside outside ⊢
  constructor <;> linarith
theorem transfer (δ normErr loss : ℝ) (e : 0 ≤ normErr)
    (bound : δ ≤ 2*normErr) (proj : normErr^2 ≤ loss) (d : 0 ≤ δ) :
    δ^2 ≤ 4*loss := by
  nlinarith [mul_nonneg (sub_nonneg.mpr bound) (show 0 ≤ 2*normErr+δ by linarith)]
#print axioms event
#print axioms transfer
end Footprint
