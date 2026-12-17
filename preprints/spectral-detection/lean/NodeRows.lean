import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Normalized cardinal polynomials for a nonnegative ordered interpolation grid.
The coefficient comparison works on every such grid, without a Chebyshev assumption. -/

noncomputable section
open Polynomial Finset
namespace Detection
variable {N : ℕ} {s : ℝ} {v : Fin (N+1) → ℝ}

private def fac (s x : ℝ) : ℝ[X] := C (s-x)⁻¹ * (X + C x)

def nodeRow (v : Fin (N+1) → ℝ) (s : ℝ) (i : Fin (N+1)) : ℝ[X] :=
  ∏ j ∈ univ.erase i, fac s (v j)

private theorem fac_zero (p : ℝ[X]) (s x : ℝ) :
    (fac s x * p).coeff 0 = (s-x)⁻¹ * (x * p.coeff 0) := by
  simp [fac, mul_assoc]

private theorem fac_succ (p : ℝ[X]) (s x : ℝ) (k : ℕ) :
    (fac s x * p).coeff (k+1) =
      (s-x)⁻¹ * (p.coeff k + x * p.coeff (k+1)) := by
  rw [fac, mul_assoc, coeff_C_mul, add_mul, coeff_add, coeff_X_mul, coeff_C_mul]

private theorem prod_nonneg_coeff (hv : ∀ i, 0 ≤ v i) (hs : ∀ i, v i < s)
    (T : Finset (Fin (N+1))) (k : ℕ) :
    0 ≤ (∏ j ∈ T, fac s (v j)).coeff k := by
  induction T using Finset.induction_on generalizing k with
  | empty => simp [coeff_one]; split <;> simp
  | @insert j T hj ih =>
    rw [prod_insert hj]
    cases k with
    | zero =>
      rw [fac_zero]
      exact mul_nonneg (inv_pos.mpr (sub_pos.mpr (hs j))).le (mul_nonneg (hv j) (ih 0))
    | succ k =>
      rw [fac_succ]
      exact mul_nonneg (inv_pos.mpr (sub_pos.mpr (hs j))).le
        (add_nonneg (ih k) (mul_nonneg (hv j) (ih _)))

private theorem prod_pos_coeff (hv : ∀ i, 0 ≤ v i) (hs : ∀ i, v i < s)
    (T : Finset (Fin (N+1))) (hp : ∀ j ∈ T, 0 < v j) (k : ℕ) (hk : k ≤ T.card) :
    0 < (∏ j ∈ T, fac s (v j)).coeff k := by
  induction T using Finset.induction_on generalizing k with
  | empty =>
    simp at hk
    simp [hk]
  | @insert j T hj ih =>
    rw [prod_insert hj]
    rw [card_insert_of_notMem hj] at hk
    have ht := ih (fun i hi => hp i (mem_insert_of_mem hi))
    cases k with
    | zero =>
      rw [fac_zero]
      exact mul_pos (inv_pos.mpr (sub_pos.mpr (hs j)))
        (mul_pos (hp j (mem_insert_self _ _)) (ht 0 (Nat.zero_le _)))
    | succ k =>
      rw [fac_succ]
      exact mul_pos (inv_pos.mpr (sub_pos.mpr (hs j)))
        (add_pos_of_pos_of_nonneg (ht k (Nat.le_of_succ_le_succ hk))
          (mul_nonneg (hv j) (prod_nonneg_coeff hv hs T _)))

theorem nodeRow_nonneg (hv : ∀ i, 0 ≤ v i) (hs : ∀ i, v i < s)
    (i : Fin (N+1)) (k : ℕ) : 0 ≤ (nodeRow v s i).coeff k :=
  prod_nonneg_coeff hv hs _ _

theorem nodeRow_pos (hm : StrictMono v) (hv : ∀ i, 0 ≤ v i) (hs : ∀ i, v i < s)
    {k : ℕ} (hk : k ≤ N) : 0 < (nodeRow v s 0).coeff k := by
  apply prod_pos_coeff hv hs
  · intro j hj
    exact (hv 0).trans_lt (hm (Fin.pos_of_ne_zero (mem_erase.mp hj).1))
  · simpa [card_erase_of_mem] using hk

private theorem fac_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < s)
    (p : ℝ[X]) (hp : ∀ k, 0 ≤ p.coeff k) (k : ℕ) :
    (fac s x * p).coeff k ≤ (fac s y * p).coeff k := by
  have hr : (s-x)⁻¹ ≤ (s-y)⁻¹ :=
    inv_anti₀ (sub_pos.mpr hy) (sub_le_sub_left hxy s)
  have hn := (inv_pos.mpr (sub_pos.mpr hy)).le
  cases k with
  | zero =>
    rw [fac_zero, fac_zero]
    exact mul_le_mul hr (mul_le_mul_of_nonneg_right hxy (hp _)) (mul_nonneg hx (hp _)) hn
  | succ k =>
    rw [fac_succ, fac_succ]
    exact mul_le_mul hr (add_le_add le_rfl (mul_le_mul_of_nonneg_right hxy (hp _)))
      (add_nonneg (hp _) (mul_nonneg hx (hp _))) hn

theorem nodeRow_antitone (hm : StrictMono v) (hv : ∀ i, 0 ≤ v i) (hs : ∀ i, v i < s)
    (k : ℕ) : Antitone (fun i => (nodeRow v s i).coeff k) := by
  intro i j hij
  rcases hij.eq_or_lt with eq|lt
  · rw [eq]
  have hi : i ∈ (univ.erase j) := mem_erase.mpr ⟨lt.ne,mem_univ _⟩
  have hj : j ∈ (univ.erase i) := mem_erase.mpr ⟨lt.ne',mem_univ _⟩
  dsimp only [nodeRow]
  rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ hj, erase_right_comm (a := j) (b := i)]
  exact fac_le (hv i) (hm lt).le (hs j) _ (prod_nonneg_coeff hv hs _) k

private theorem reflect_factor (x y : ℝ) (h : y < s) :
    (Lagrange.basisDivisor x y).comp (C (-1) * X) =
      C ((Lagrange.basisDivisor x y).eval s * (-1)) * fac s y := by
  simp only [Lagrange.basisDivisor, mul_comp, C_comp, sub_comp, X_comp,
    eval_mul, eval_sub, eval_C, eval_X, fac, map_mul, map_neg, map_one]
  have he : C (s-y) * C (s-y)⁻¹ = (1 : ℝ[X]) := by
    rw [← map_mul, mul_inv_cancel₀ (sub_pos.mpr h).ne', map_one]
  linear_combination (C (x-y)⁻¹ * (X + C y)) * he

theorem nodeRow_coeff (hs : ∀ i, v i < s) (i : Fin (N+1)) (k : ℕ) :
    (Lagrange.basis univ v i).coeff k =
      (Lagrange.basis univ v i).eval s * ((-1:ℝ)^(N+k)) * (nodeRow v s i).coeff k := by
  have eq : (Lagrange.basis univ v i).comp (C (-1) * X) =
      C ((Lagrange.basis univ v i).eval s * (-1)^N) * nodeRow v s i := by
    rw [Lagrange.basis, Polynomial.prod_comp, eval_prod, nodeRow]
    simp_rw [fun j => reflect_factor (v i) (v j) (hs j)]
    rw [prod_mul_distrib, ← map_prod, prod_mul_distrib, prod_const,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hc := congrArg (fun p : ℝ[X] => p.coeff k) eq
  simp only [comp_C_mul_X_coeff, coeff_C_mul] at hc
  have hu : ((-1:ℝ)^k)^2 = 1 := by rw [← pow_mul, mul_comm k, pow_mul]; norm_num
  rw [pow_add]
  linear_combination ((-1:ℝ)^k) * hc - (Lagrange.basis univ v i).coeff k * hu

#print axioms nodeRow_nonneg
#print axioms nodeRow_pos
#print axioms nodeRow_antitone
#print axioms nodeRow_coeff
end Detection
