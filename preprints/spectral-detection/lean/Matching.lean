import Detection
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp

/-! Extract extremal probability weights by applying a perturbed evaluation
functional to the Lagrange basis. Error zero is included. -/
noncomputable section
open Polynomial Finset
namespace Detection
variable {N : ℕ}

def budget (N : ℕ) (P : ℝ[X]) (e : ℕ → ℝ) :=
  ∑ k ∈ range (N+1), e k * |P.coeff k|

def debit (P : ℝ[X]) (e : ℕ → ℝ) (k : ℕ) :=
  if 0 ≤ P.coeff k then 2 * e k else -(2 * e k)

def loss (N : ℕ) (g : ℕ → ℝ) (f : ℝ[X]) :=
  ∑ k ∈ range (N+1), g k * f.coeff k

def weight (v : Fin (N+1) → ℝ) (s h : ℝ) (g : ℕ → ℝ) (i : Fin (N+1)) :=
  h * (Lagrange.basis univ v i).eval s - loss N g (Lagrange.basis univ v i)

theorem budget_eq (N : ℕ) (P : ℝ[X]) (e : ℕ → ℝ) :
    loss N (debit P e) P = 2 * budget N P e := by
  unfold loss budget
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold debit
  split
  · rename_i hk
    rw [abs_of_nonneg hk]
    ring
  · rename_i hk
    rw [abs_of_neg (lt_of_not_ge hk)]
    ring

theorem interpolation {v : Fin (N+1) → ℝ} (hv : StrictMono v)
    (s h : ℝ) (g : ℕ → ℝ) (f : ℝ[X]) (hf : f.natDegree ≤ N) :
    ∑ i, weight v s h g i * f.eval (v i) = h * f.eval s - loss N g f := by
  have hd : f.degree < ↑(univ : Finset (Fin (N+1))).card := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hf
  have eq := (Lagrange.eq_interpolate hv.injective.injOn hd).symm
  rw [Lagrange.interpolate_apply] at eq
  have ev := congrArg (eval s) eq
  simp only [eval_finsetSum, eval_mul, eval_C] at ev
  have cf (k : ℕ) := congrArg (fun t : ℝ[X] => t.coeff k) eq
  simp only [finsetSum_coeff, coeff_C_mul] at cf
  simp only [weight, loss, sub_mul, sum_sub_distrib, sum_mul]
  rw [sum_comm (s := univ) (t := range (N+1))]
  congr 1
  · rw [← ev, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · apply sum_congr rfl
    intro k _
    rw [← cf k, mul_sum]
    exact sum_congr rfl fun i _ => by ring

theorem moments {v : Fin (N+1) → ℝ} (hv : StrictMono v)
    (s h : ℝ) (g : ℕ → ℝ) (k : ℕ) (hk : k ≤ N) :
    ∑ i, weight v s h g i * (v i)^k = h*s^k - g k := by
  have H := interpolation hv s h g (X^k) (by simpa using hk)
  simpa [loss, coeff_X_pow, mul_ite, Nat.lt_succ_of_le hk] using H

theorem totals {v : Fin (N+1) → ℝ} (hv : StrictMono v)
    (s h : ℝ) (P : ℝ[X]) (hp : P.natDegree ≤ N)
    (e : ℕ → ℝ) (ez : e 0 = 0)
    (hsign : ∀ i, P.eval (v i) * weight v s h (debit P e) i =
       |weight v s h (debit P e) i|) :
    (∑ i, weight v s h (debit P e) i) = h ∧
    (∑ i, |weight v s h (debit P e) i|) = h * P.eval s - 2 * budget N P e := by
  constructor
  · simpa [debit, ez] using moments hv s h (debit P e) 0 (Nat.zero_le N)
  · rw [← budget_eq, ← interpolation hv s h (debit P e) P hp]
    exact sum_congr rfl fun i _ => by rw [mul_comm, hsign]

#print axioms interpolation
#print axioms moments
#print axioms totals
end Detection
