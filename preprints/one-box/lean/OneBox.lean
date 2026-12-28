import Mathlib
/-! Core of ONE-BOX.md. Inputs taken as hypotheses: the identity (*) and monotonicity of C (F2). -/
namespace OneBox
open Finset
/-- F1: doubling the time squares the excited weight (finite spectrum). -/
theorem double {ι : Type} (s : Finset ι) (r : ι → ℝ) (t : ℕ) (h : ∀ i ∈ s, 0 ≤ r i) :
    ∑ i ∈ s, r i ^ (2*t) ≤ (∑ i ∈ s, r i ^ t)^2 := by
  have : ∀ i ∈ s, r i ^ (2*t) = (r i ^ t)^2 := fun i _ => by rw [mul_comm, pow_mul]
  rw [sum_congr rfl this]
  rw [sq (∑ i ∈ s, r i ^ t), sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => r j ^ t) (fun j hj => pow_nonneg (h j hj) t) hi) (pow_nonneg (h i hi) t)
/-- Growth lemma. X21 = X(2a;a) etc, v = exp X(a;2a) - 1, C1,C2,C4 = C(a),C(2a),C(4a). -/
theorem growth {a v X21 X41 X14 C1 C2 C4 : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hC4 : 0 ≤ C4) (hC : C2 ≤ C1)
    (star2 : 2*a*C1 - a*C2 = X21 - Real.log (1+v))
    (star4 : 4*a*C1 - a*C4 = X41 - X14) (f1 : X14 ≤ Real.log (1+v^2)) : X41 ≤ 4*X21 := by
  have h : Real.log (1+v^2) ≤ 4*Real.log (1+v) := by
    have : (4:ℝ)*Real.log (1+v) = Real.log ((1+v)^4) := by rw [Real.log_pow]; norm_num
    rw [this]; apply Real.log_le_log (by positivity); nlinarith [pow_nonneg hv 3, pow_nonneg hv 4, sq_nonneg v]
  have h1 := mul_le_mul_of_nonneg_left hC ha
  have h2 := mul_nonneg ha hC4
  linarith
/-- Contraction: the smallness parameter squares at every doubling. -/
theorem contract {K : ℝ} (hK : 0 < K) (w : ℕ → ℝ) (h0 : ∀ k, 0 ≤ w k) (small : K*w 0 < 1)
    (step : ∀ k, w k ≤ w 0 → w (k+1) ≤ K*(w k)^2) : ∀ k, K*w k ≤ (K*w 0)^(2^k) ∧ w k ≤ w 0 := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1,h2⟩ := ih
    have hs := step k h2
    have hn := mul_nonneg hK.le (h0 k)
    constructor
    · calc K*w (k+1) ≤ (K*w k)^2 := by nlinarith
        _ ≤ ((K*w 0)^(2^k))^2 := by gcongr
        _ = _ := by rw [← pow_mul, pow_succ]
    · have : K*w k ≤ 1 := (mul_le_mul_of_nonneg_left h2 hK.le).trans small.le
      nlinarith [h0 k]
/-- Gap bound uniform in k: exp(-2^k L g) ≤ q^(2^k) gives g ≥ ln(1/q)/L. -/
theorem gap {q L g : ℝ} (_hq : 0 < q) (hL : 0 < L) (k : ℕ)
    (h : Real.exp (-(2^k*L*g)) ≤ q^(2^k)) : Real.log (1/q)/L ≤ g := by
  have h' := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, Real.log_pow] at h'
  push_cast at h'
  have hp : (0:ℝ) < 2^k := by positivity
  rw [div_le_iff₀ hL, one_div, Real.log_inv]
  have : (2:ℝ)^k * (-(L*g)) ≤ 2^k * Real.log q := by linarith
  have := le_of_mul_le_mul_left this hp
  linarith
end OneBox
#print axioms OneBox.double
#print axioms OneBox.growth
#print axioms OneBox.contract
#print axioms OneBox.gap
