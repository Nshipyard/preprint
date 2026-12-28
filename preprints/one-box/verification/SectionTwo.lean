import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

/- Independent checks of every rational barrier in Section 2, v1.
   Arguments are the printed integer entries in units of 1/10000. -/
namespace OneBoxV1

noncomputable def value (n : ℕ) : ℝ := n / (10000 : ℝ)
noncomputable def errorTerm (c : ℝ) : ℝ := (c / (1 - c)) ^ 2

def width (i j : ℕ) : Prop :=
  0 < 4 * value i ∧ 4 * value i < 1/2 ∧
  0 < value j ∧ value j < 1/2 ∧
  4 * value i ≤ 2 * value j - errorTerm (value j)

def finalStep (i j : ℕ) (exactSquare : ℝ) : Prop :=
  errorTerm (value j) = exactSquare ∧
  exactSquare ≤ 19/20 * value i ∧ 2 * value i ≤ 19/20

theorem dimensionTwo :
    width 860 2070 ∧ finalStep 860 2070 (42849/628849) := by
  norm_num [width, finalStep, value, errorTerm]

theorem dimensionThree :
    width 300 630 ∧ width 630 1410 ∧ finalStep 300 1410 (19881/737881) := by
  norm_num [width, finalStep, value, errorTerm]

theorem dimensionFour :
    width 99 201 ∧ width 201 412 ∧ width 412 870 ∧
    finalStep 99 870 (7569/833569) := by
  norm_num [width, finalStep, value, errorTerm]

end OneBoxV1

#print axioms OneBoxV1.dimensionTwo
#print axioms OneBoxV1.dimensionThree
#print axioms OneBoxV1.dimensionFour

/- Section 2 of one-box v1. These scalar checks assume the two trace
   inequalities and do not construct the transfer operator. -/
namespace OneBoxV1
open Real

noncomputable def F (u : ℝ) := log (1 + (exp u - 1)^2)
noncomputable def H (u : ℝ) := 2*u - F u

theorem expH (u : ℝ) : exp (H u) = exp u ^ 2 / (1 + (exp u - 1)^2) := by
  unfold H F
  rw [exp_sub, two_mul, exp_add, exp_log (by positivity), sq (exp u)]

theorem expSmall {x : ℝ} (hx : 0 ≤ x) (hu : x < 1/2) : exp x < 2 := by
  apply lt_of_le_of_lt (exp_bound_div_one_sub_of_interval hx (by linarith))
  rw [div_lt_iff₀ (by linarith : 0 < 1-x)]
  linarith

theorem increasing {x y : ℝ} (hx : 0 ≤ x) (h : x < y) (hy : y < 1/2) :
    H x < H y := by
  rw [← Real.exp_lt_exp, expH, expH, div_lt_div_iff₀ (by positivity) (by positivity)]
  have ha := expSmall hx (h.trans hy)
  have hb := expSmall (hx.trans h.le) hy
  have hab : exp x < exp y := Real.exp_lt_exp.mpr h
  have pos : 0 < exp x + exp y - exp x * exp y := by
    linarith [mul_pos (exp_pos x) (show 0 < 2-exp y by linarith),
      mul_pos (exp_pos y) (show 0 < 2-exp x by linarith)]
  linarith only [mul_pos (sub_pos.mpr hab) pos]

theorem scaledF {s c : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hc : 0 ≤ c) (hc1 : c < 1/2) :
    F (s*c) ≤ s^2 * (c/(1-c))^2 := by
  have hp := mul_nonneg hs hc
  have ht : s*c ≤ c := mul_le_of_le_one_left hc hs1
  have bound : exp (s*c) - 1 ≤ s*(c/(1-c)) := by
    calc
      _ ≤ 1/(1-s*c) - 1 := sub_le_sub_right
        (exp_bound_div_one_sub_of_interval hp (by linarith)) 1
      _ = s*c/(1-s*c) := by
        rw [sub_eq_iff_eq_add, div_eq_iff (by linarith : 1-s*c ≠ 0)]
        rw [add_mul, div_mul_cancel₀ _ (by linarith : 1-s*c ≠ 0)]
        ring
      _ ≤ s*c/(1-c) := div_le_div_of_nonneg_left hp (by linarith) (by linarith)
      _ = _ := mul_div_assoc _ _ _
  have lo : 0 ≤ exp (s*c)-1 := by linarith [Real.add_one_le_exp (s*c)]
  unfold F
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+(exp (s*c)-1)^2 by positivity)
  rw [← mul_pow]
  exact le_trans (by linarith only [hlog] : _ ≤ (exp (s*c)-1)^2)
    (pow_le_pow_left₀ lo bound 2)

theorem widthStep {s b c x y : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hb : 4*b < 1/2) (hc : 0 ≤ c) (hc1 : c < 1/2)
    (barrier : 4*b ≤ 2*c - (c/(1-c))^2)
    (start : x ≤ s*b) (coarse : y ≤ 4*x) (trace : H y ≤ 4*x) :
    y ≤ s*c := by
  have sc := mul_nonneg hs hc
  have hu : y < 1/2 := by
    rcases hs.eq_or_lt with he | hp
    · rw [← he, zero_mul] at start
      linarith
    · linarith [mul_lt_mul_of_pos_left hb hp]
  have hs2 : s^2 ≤ s := by nlinarith
  have hcmp : H y ≤ H (s*c) := by
    unfold H at trace ⊢
    linarith only [trace, start, scaledF hs hs1 hc hc1,
      mul_le_mul_of_nonneg_left barrier hs,
      mul_le_mul_of_nonneg_right hs2 (sq_nonneg (c/(1-c)))]
  exact le_of_not_gt fun h => (not_lt_of_ge hcmp) (increasing sc h hu)

end OneBoxV1
#print axioms OneBoxV1.expH
#print axioms OneBoxV1.expSmall
#print axioms OneBoxV1.increasing
#print axioms OneBoxV1.scaledF
#print axioms OneBoxV1.widthStep

namespace OneBoxV1
open Real

/-- The two scalar consequences used at each exchange of axes. -/
def exchange (x y : ℝ) : Prop := y ≤ 4*x ∧ H y ≤ 4*x

theorem fourRecurrence {s x y₁ y₂ y₃ uNext : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hx : x ≤ s * value 99)
    (e₁ : exchange x y₁) (e₂ : exchange y₁ y₂) (e₃ : exchange y₂ y₃)
    (hy : 0 ≤ y₃) (time : uNext ≤ F y₃) :
    uNext ≤ (19/20) * value 99 * s^2 := by
  obtain ⟨a, b, c, fin⟩ := dimensionFour
  have move {i j : ℕ} {x y : ℝ} (p : width i j) (start : x ≤ s * value i)
      (ex : exchange x y) : y ≤ s * value j := by
    obtain ⟨_, hi, hj, hj', bar⟩ := p
    exact widthStep hs hs1 hi hj.le hj' bar start ex.1 ex.2
  have last := move c (move b (move a hx e₁) e₂) e₃
  have h₀ : 0 ≤ exp y₃ - 1 := by linarith [Real.add_one_le_exp y₃]
  have mono : F y₃ ≤ F (s * value 870) := by
    unfold F
    apply Real.log_le_log (by positivity)
    exact add_le_add_right (pow_le_pow_left₀ h₀
      (sub_le_sub_right (Real.exp_le_exp.mpr last) 1) 2) 1
  have he : errorTerm (value 870) ≤ 19/20 * value 99 := fin.1.le.trans fin.2.1
  calc
    uNext ≤ F (s * value 870) := time.trans mono
    _ ≤ s^2 * errorTerm (value 870) :=
      scaledF hs hs1 (by norm_num [value]) (by norm_num [value])
    _ ≤ s^2 * (19/20 * value 99) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = _ := mul_comm _ _

end OneBoxV1
#print axioms OneBoxV1.fourRecurrence

namespace OneBoxV1
open Real

/-- For each k, s k denotes U(2^k L) / B₄. Each exchange supplies
    the two scalar trace comparisons of the manuscript. The last assumption
    retains one positive excited eigenvalue at the selected k. -/
theorem fourGap (s : ℕ → ℝ) (nn : ∀ n, 0 ≤ s n) (small : s 0 ≤ 1)
    (traces : ∀ n, ∃ a b c : ℝ,
      exchange (s n * value 99) a ∧ exchange a b ∧ exchange b c ∧
      0 ≤ c ∧ s (n+1) * value 99 ≤ F c)
    {L g : ℝ} (hL : 0 < L) (k : ℕ)
    (excited : exp (-(2^k * L * g)) ≤ exp (s k * value 99) - 1) :
    log (20/19) / L ≤ g := by
  have hB : 0 < value 99 := by norm_num [value]
  have step (n : ℕ) (h : s n ≤ 1) : s (n+1) ≤ 19/20 * (s n)^2 := by
    obtain ⟨a,b,c,e₁,e₂,e₃,hc,ht⟩ := traces n
    have Hn := fourRecurrence (nn n) h le_rfl e₁ e₂ e₃ hc ht
    apply le_of_mul_le_mul_right _ hB
    linarith only [Hn]
  have it (n : ℕ) : s n ≤ 1 ∧ 19/20 * s n ≤ (19/20 : ℝ)^(2^n : ℕ) := by
    induction n with
    | zero => exact ⟨small, by norm_num; linarith⟩
    | succ n ih =>
      have u := step n ih.1
      constructor
      · nlinarith [nn n, ih.1]
      · rw [pow_succ (2 : ℕ) n, pow_mul]
        exact le_trans (by linarith only [u] : 19/20 * s (n+1) ≤ (19/20 * s n)^2)
          (pow_le_pow_left₀ (by have := nn n; positivity) ih.2 2)
  have lo := mul_nonneg (nn k) hB.le
  have hi : s k * value 99 ≤ 1/2 := by
    have h := (it k).1
    norm_num [value]
    linarith
  have cmp : exp (-(2^k * L * g)) ≤ (19/20 : ℝ)^(2^k : ℕ) := by
    apply le_trans excited
    apply le_trans _ (it k).2
    have he := exp_bound_div_one_sub_of_interval lo (by linarith)
    apply le_trans (sub_le_sub_right he 1)
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith : 0 < 1 - s k * value 99)]
    have p := mul_le_mul_of_nonneg_left hi (nn k)
    norm_num [value] at p ⊢
    nlinarith [nn k]
  have hlog := Real.log_le_log (Real.exp_pos _) cmp
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  rw [div_le_iff₀ hL, show (20/19:ℝ) = (19/20)⁻¹ by norm_num, Real.log_inv]
  have t : -(L*g) ≤ log (19/20) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^k by positivity)
    linarith only [hlog]
  linarith only [t]

end OneBoxV1
#print axioms OneBoxV1.fourGap
