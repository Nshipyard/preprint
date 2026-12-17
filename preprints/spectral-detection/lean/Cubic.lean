import Sharp
import Mathlib.Tactic.FinCases

/-! The actual degree-three detector, its budget and both sign tests. -/
open Polynomial
noncomputable section
namespace Detection

def err3 (e : ℝ) (k : ℕ) := if k = 0 then 0 else e

theorem cubic_detector : detector 0 (1/2) 3 =
    C 256 * X^3 - C 192 * X^2 + C 36 * X^1 - 1 := by
  apply Polynomial.funext
  intro x
  rw [detector_eval,show ((3:ℕ):ℤ) = 1+2 by norm_num,Chebyshev.T_add_two,
    show (1:ℤ)+1 = 2 by rfl,Chebyshev.T_two,Chebyshev.T_one]
  simp
  ring

theorem cubic_grid : node 0 (1/2) 3 = ![0,1/8,3/8,1/2] := by
  have h : Real.cos (2*Real.pi/3) = -(1/2) := by
    rw [show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  funext i
  fin_cases i <;> norm_num [node,Chebyshev.node,h,Real.cos_pi_div_three,
    show 3*Real.pi/3 = Real.pi by ring]

theorem cubic_cost (e : ℝ) :
    budget 3 (detector 0 (1/2) 3) (err3 e) = 484*e ∧
    (detector 0 (1/2) 3).eval (3/4) = 26 ∧
    threshold 0 (1/2) (3/4) 3 (err3 e) = (2+968*e)/27 := by
  norm_num [threshold,budget,cubic_detector,Finset.sum_range_succ,err3,
    coeff_X,coeff_C_mul,coeff_X_pow,coeff_one]
  constructor <;> ring

def w3 (e : ℝ) := weight (node 0 (1/2) 3) (3/4)
  (threshold 0 (1/2) (3/4) 3 (err3 e)) (debit (detector 0 (1/2) 3) (err3 e))

theorem cubic_system (e : ℝ) :
    let w := w3 e
    let h := (2+968*e)/27
    w 0 + w 1 + w 2 + w 3 = h ∧
    w 1/8 + 3*w 2/8 + w 3/2 = h*3/4 - 2*e ∧
    w 1/64 + 9*w 2/64 + w 3/4 = h*9/16 + 2*e ∧
    w 1/512 + 27*w 2/512 + w 3/8 = h*27/64 - 2*e := by
  have H (k : ℕ) (hk : k ≤ 3) := moments
    (node_mono (show 0 < 3 by decide) (show (0:ℝ)<1/2 by norm_num))
    (3/4) (threshold 0 (1/2) (3/4) 3 (err3 e)) (debit (detector 0 (1/2) 3) (err3 e)) k hk
  change ∀ k ≤ 3, ∑ i, w3 e i * (node 0 (1/2) 3 i)^k =
    threshold 0 (1/2) (3/4) 3 (err3 e)*(3/4)^k - debit (detector 0 (1/2) 3) (err3 e) k at H
  rw [cubic_grid,(cubic_cost e).2.2,cubic_detector] at H
  have a := H 0 (by decide)
  have b := H 1 (by decide)
  have c := H 2 (by decide)
  have d := H 3 (by decide)
  norm_num [Fin.sum_univ_succ,show (2 : Fin 3).succ = (3 : Fin 4) by rfl,debit,err3,coeff_C_mul,coeff_X_pow,coeff_one] at a b c d
  dsimp only
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c],by linarith only [d]⟩

theorem cubic_signs (e : ℝ) : SignOK 0 (1/2) (3/4) 3 (err3 e) ↔
    w3 e 0 ≤ 0 ∧ 0 ≤ w3 e 1 ∧ w3 e 2 ≤ 0 ∧ 0 ≤ w3 e 3 := by
  change (∀ i, 0 ≤ (detector 0 (1/2) 3).eval (node 0 (1/2) 3 i) * w3 e i) ↔ _
  norm_num [Fin.forall_fin_succ,show (2 : Fin 3).succ = (3 : Fin 4) by rfl,cubic_grid,cubic_detector]

theorem noisy_example : IsGreatest {h | Feasible 0 (1/2) (3/4) 3 (err3 (1/10000)) h}
    (2621/33750) ∧ (2621:ℝ)/33750 < 1/10 ∧ ¬ SignOK 0 (1/2) (3/4) 3 (err3 (1/50)) := by
  have hs : SignOK 0 (1/2) (3/4) 3 (err3 (1/10000)) := by
    rw [cubic_signs]
    obtain ⟨a,b,c,d⟩ := cubic_system (1/10000)
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have H := sharp_noisy (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by simp [err3]) (by intro k _; unfold err3; split <;> norm_num) hs
  rw [(cubic_cost _).2.2] at H
  refine ⟨by convert H using 1; norm_num,by norm_num,?_⟩
  rw [cubic_signs]
  obtain ⟨a,b,c,d⟩ := cubic_system (1/50)
  intro h
  linarith [h.1]

#print axioms cubic_detector
#print axioms cubic_cost
#print axioms noisy_example
end Detection
