import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Detection
theorem upper (D b h u v : ℝ) (hd : 1 < D) (hu : u ≤ 1)
    (hv : h*D-(1-h) ≤ v) (he : v-u ≤ 2*b) :
    h ≤ (2+2*b)/(1+D) := by
  apply (le_div_iff₀ (by linarith : 0 < 1+D)).2
  linarith

variable {ι : Type*} [Fintype ι]
noncomputable def pos (x : ℝ) := (|x| + x) / 2
noncomputable def neg (x : ℝ) := (|x| - x) / 2

theorem split (w : ι → ℝ) (h D b : ℝ) (hh : 0 ≤ h)
    (hc : h*(1+D) = 2+2*b) (hw : ∑ i, w i = h)
    (ha : ∑ i, |w i| = h*D-2*b) :
    (∀ i, 0 ≤ pos (w i) ∧ 0 ≤ neg (w i)) ∧
    (∑ i, pos (w i)) = 1 ∧ (∑ i, neg (w i)) + h = 1 ∧ 0 ≤ h := by
  refine ⟨fun i => ?_, ?_, ?_, hh⟩
  · unfold pos neg
    constructor <;> linarith [le_abs_self (w i), neg_le_abs (w i)]
  · simp only [pos, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, ha, hw]
    linarith
  · simp only [neg, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ha, hw]
    linarith

theorem matchMoment (w f : ι → ℝ) (h fs err : ℝ)
    (interp : ∑ i, w i * f i = h*fs - err) :
    (∑ i, neg (w i)*f i) + h*fs - (∑ i, pos (w i)*f i) = err := by
  have eq : ∑ i, (pos (w i)*f i - neg (w i)*f i) = h*fs - err := by
    rw [← interp]
    apply Finset.sum_congr rfl
    intro i _
    unfold pos neg
    ring
  rw [Finset.sum_sub_distrib] at eq
  linarith
#print axioms upper
#print axioms split
#print axioms matchMoment
end Detection

namespace Detection
-- The finite error functional is bounded on any common record.
theorem record {ι : Type*} [Fintype ι] (p x y z e : ι → ℝ)
    (hx : ∀ i, |x i - z i| ≤ e i) (hy : ∀ i, |y i - z i| ≤ e i) :
    (∑ i, p i * x i) - (∑ i, p i * y i) ≤ 2 * ∑ i, e i * |p i| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  have d : |x i - y i| ≤ 2 * e i := by
    have a := abs_le.mp (hx i)
    have b := abs_le.mp (hy i)
    rw [abs_le]
    constructor <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left d (abs_nonneg (p i))]

theorem midpoint (x y e : ℝ) (h : |x-y| ≤ 2*e) :
    |x-(x+y)/2| ≤ e ∧ |y-(x+y)/2| ≤ e := by
  rw [abs_le] at h
  constructor <;> rw [abs_le] <;> constructor <;> linarith
#print axioms record
#print axioms midpoint
end Detection
