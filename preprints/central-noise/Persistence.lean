import Channel
import Mathlib.Analysis.SpecialFunctions.Exp
open Filter
namespace Noise

/-- A lower envelope for the two diagonal spin correlations survives
the edge channel and the fixed noise step, with one constant for all n. -/
theorem persistence (r a k : ℝ) (hr : 0 < r) (ha : 0 < a) (hk : 0 < k)
    (scale x y z w raw noisy : ℕ → ℝ)
    (diag : ∀ᶠ n in atTop, k * scale n ≤ x n ∧ k * scale n ≤ y n)
    (cross : ∀ᶠ n in atTop, 0 ≤ z n ∧ 0 ≤ w n)
    (spin : ∀ n, raw n = a^2*(x n+y n+z n+w n))
    (step : ∀ n, noisy n = r^8*raw n) :
    ∃ C : ℝ, 0 < C ∧ 0 < C*r^8 ∧ ∀ᶠ n in atTop, C*r^8*scale n ≤ noisy n := by
  refine ⟨2*a^2*k, by positivity, by positivity, ?_⟩
  filter_upwards [diag,cross] with n h g
  rw [step, spin]
  convert lower _ _ _ _ a r _ h.1 h.2 g.1 g.2 using 1 <;> ring

/-- Sign pairing of the exponential tilt. -/
theorem pairedTilt (κ x : ℝ) (hk : 0 < κ) (hx : x ≠ 0) :
    0 < x*Real.exp (κ*x) + (-x)*Real.exp (κ*(-x)) := by
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
  rcases lt_or_gt_of_ne hx with h|h
  · exact mul_pos_of_neg_of_neg h (sub_neg.mpr (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left (by linarith) hk)))
  · exact mul_pos h (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) hk)))

#print axioms persistence
#print axioms pairedTilt
end Noise
