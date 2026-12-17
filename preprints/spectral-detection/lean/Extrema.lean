import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The affine detector of §3, its ordered alternating grid, and signs of the
Lagrange coefficients for extrapolation to a point strictly to the right. -/

namespace Detection

open Polynomial

noncomputable def detector (a r : ℝ) (N : ℕ) : ℝ[X] :=
  (Chebyshev.T ℝ (N : ℤ)).comp (C ((r-a)⁻¹) * (C 2 * X - C (a+r)))

/-- Index the classical grid in increasing order, starting at the left endpoint. -/
noncomputable def node (a r : ℝ) (N : ℕ) (i : Fin (N+1)) : ℝ :=
  (a+r+(r-a)*Chebyshev.node N (N-i.val))/2

variable {a r s x : ℝ} {N : ℕ}

theorem detector_degree (a r : ℝ) (N : ℕ) : (detector a r N).natDegree ≤ N := by
  rw [detector, natDegree_comp, Chebyshev.natDegree_T, Int.natAbs_natCast]
  apply mul_le_of_le_one_right (Nat.zero_le N)
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans natDegree_X.le) (by simp)

theorem detector_eval (a r x : ℝ) (N : ℕ) :
    (detector a r N).eval x =
      (Chebyshev.T ℝ (N : ℤ)).eval ((2*x-a-r)/(r-a)) := by
  rw [detector, eval_comp]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  rw [← sub_sub, div_eq_mul_inv, mul_comm ((r-a)⁻¹)]

theorem detector_abs (N : ℕ) (har : a < r) (hx : x ∈ Set.Icc a r) :
    |(detector a r N).eval x| ≤ 1 := by
  rw [detector_eval]
  apply Chebyshev.abs_eval_T_real_le_one
  rw [abs_le, le_div_iff₀ (sub_pos.mpr har), div_le_iff₀ (sub_pos.mpr har)]
  constructor <;> linarith [hx.1, hx.2]

theorem detector_gt (hN : 0 < N) (har : a < r) (hs : r < s) :
    1 < (detector a r N).eval s := by
  rw [detector_eval]
  apply Chebyshev.one_lt_eval_T_real (Int.natCast_ne_zero.mpr hN.ne')
  rw [lt_div_iff₀ (sub_pos.mpr har)]
  linarith

theorem detector_cosh (N : ℕ) (har : a < r) (hx : r ≤ x) :
    (detector a r N).eval x = Real.cosh (N * Real.arcosh ((2*x-a-r)/(r-a))) := by
  have h : 1 ≤ (2*x-a-r)/(r-a) := (le_div_iff₀ (sub_pos.mpr har)).mpr (by linarith)
  rw [detector_eval, ← Real.cosh_arcosh h, Chebyshev.T_real_cosh, Real.cosh_arcosh h,
    Int.cast_natCast]

theorem detector_mono (hN : 0 < N) (har : a < r) :
    StrictMonoOn (detector a r N).eval (Set.Ici r) := by
  intro u hu v hv huv
  change r ≤ u at hu
  change r ≤ v at hv
  have h₁ : 1 ≤ (2*u-a-r)/(r-a) := (le_div_iff₀ (sub_pos.mpr har)).mpr (by linarith)
  have h₂ : 1 ≤ (2*v-a-r)/(r-a) := (le_div_iff₀ (sub_pos.mpr har)).mpr (by linarith)
  change (detector a r N).eval u < (detector a r N).eval v
  rw [detector_cosh N har hu, detector_cosh N har hv]
  apply Real.cosh_strictMonoOn
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.arcosh_nonneg h₁)
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.arcosh_nonneg h₂)
  · apply mul_lt_mul_of_pos_left _ (Nat.cast_pos.mpr hN)
    apply Real.strictMonoOn_arcosh (zero_lt_one.trans_le h₁) (zero_lt_one.trans_le h₂)
    exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr har)

theorem node_mem (har : a < r) (i : Fin (N+1)) :
    node a r N i ∈ Set.Icc a r := by
  have h := Chebyshev.node_mem_Icc (n := N) (i := N-i.val)
  have l := mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr har.le)
  have u := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr har.le)
  unfold node
  constructor <;> linarith

theorem node_mono (_hN : 0 < N) (har : a < r) : StrictMono (node a r N) := by
  intro i j hij
  have hj := j.is_le
  have hij' : i.val < j.val := hij
  have h := Chebyshev.node_lt (n := N) (j := N-i.val) (i := N-j.val)
    (Nat.sub_le _ _) (by omega)
  unfold node
  exact div_lt_div_of_pos_right
    (add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.mpr har)) _) (by norm_num)

theorem detector_node (_hN : 0 < N) (har : a < r) (i : Fin (N+1)) :
    (detector a r N).eval (node a r N i) = (-1 : ℝ)^(N-i.val) := by
  have h : (2*node a r N i-a-r)/(r-a) = Chebyshev.node N (N-i.val) := by
    rw [div_eq_iff (sub_ne_zero.mpr har.ne')]
    unfold node
    ring
  rw [detector_eval, h]
  exact Chebyshev.eval_T_real_node (Finset.mem_Iic.mpr (Nat.sub_le _ _))

theorem basis_pos (hN : 0 < N) (har : a < r) (hs : r < s) (i : Fin (N+1)) :
    0 < (detector a r N).eval (node a r N i) *
      (Lagrange.basis Finset.univ (node a r N) i).eval s := by
  let d := fun j : Fin (N+1) =>
    (Lagrange.basisDivisor (node a r N i) (node a r N j)).eval s
  have hpos : 0 < ∏ j ∈ Finset.Iio i, d j := by
    apply Finset.prod_pos
    intro j hj
    simp only [d, Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
    exact mul_pos (inv_pos.mpr (sub_pos.mpr (node_mono hN har (Finset.mem_Iio.mp hj))))
      (sub_pos.mpr ((node_mem har j).2.trans_lt hs))
  have hneg : 0 < ∏ j ∈ Finset.Ioi i, ((-1:ℝ) * d j) := by
    apply Finset.prod_pos
    intro j hj
    apply mul_pos_of_neg_of_neg neg_one_lt_zero
    simp only [d, Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
    exact mul_neg_of_neg_of_pos
      (inv_lt_zero.mpr (sub_neg.mpr (node_mono hN har (Finset.mem_Ioi.mp hj))))
      (sub_pos.mpr ((node_mem har j).2.trans_lt hs))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Ioi, Nat.add_sub_cancel] at hneg
  have split : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Ioi, Finset.mem_Iio, ne_iff_lt_or_gt]
    exact or_comm
  have disj : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
    exact Finset.disjoint_left.mpr fun j hj hk =>
      (not_lt_of_ge (Finset.mem_Ioi.mp hj).le) (Finset.mem_Iio.mp hk)
  rw [detector_node hN har, Lagrange.basis, eval_prod, split, Finset.prod_union disj,
    ← mul_assoc]
  exact mul_pos hneg hpos

/-- The equivalent inverse hyperbolic cosine expression from Theorem 2. -/
theorem detector_cutoff (N : ℕ) (har : a < r) (hs : r ≤ s) :
    2 / (1 + (detector a r N).eval s) =
      1 / Real.cosh (N / 2 * Real.arcosh ((2*s-a-r)/(r-a))) ^ 2 := by
  let y := (N : ℝ) / 2 * Real.arcosh ((2*s-a-r)/(r-a))
  have h : (N : ℝ) * Real.arcosh ((2*s-a-r)/(r-a)) = 2*y := by unfold y; ring
  rw [detector_cosh N har hs, h, Real.cosh_two_mul]
  change 2 / (1 + (Real.cosh y ^ 2 + Real.sinh y ^ 2)) = 1 / Real.cosh y ^ 2
  rw [show 1 + (Real.cosh y ^ 2 + Real.sinh y ^ 2) = 2 * Real.cosh y ^ 2 by
    linarith [Real.cosh_sq_sub_sinh_sq y]]
  rw [div_mul_eq_div_div, div_self (by norm_num : (2:ℝ) ≠ 0)]

#print axioms detector_cutoff
#print axioms detector_degree
#print axioms detector_abs
#print axioms detector_gt
#print axioms detector_mono
#print axioms detector_cosh
#print axioms node_mem
#print axioms node_mono
#print axioms detector_node
#print axioms basis_pos

end Detection
