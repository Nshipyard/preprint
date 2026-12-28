import Mathlib
/-! Sharper one-box lemma. Taken as hypotheses: identity (*), C >= 0 and C nonincreasing (ONE-BOX.md, F2). -/
namespace Sharp
/-- Y = X(4a;a), X = X(2a;a), Z = X(4a;2a), Z' = X(2a;4a), v = exp X(a;2a) - 1, Ck = C(ka). -/
theorem widen {a v X Y Z Z' X14 C1 C2 C4 : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hC4 : 0 ≤ C4) (hZ' : 0 ≤ Z')
    (hC42 : C4 ≤ C2)
    (s2 : 2*a*C1 - a*C2 = X - Real.log (1+v))
    (s4 : 4*a*C1 - a*C4 = Y - X14)
    (s24 : 4*a*C2 - 2*a*C4 = Z - Z')
    (f1 : X14 ≤ Real.log (1+v^2)) : Y ≤ 2*X + Z := by
  have h : Real.log (1+v^2) ≤ 2*Real.log (1+v) := by
    have e : (2:ℝ)*Real.log (1+v) = Real.log ((1+v)^2) := by rw [Real.log_pow]; norm_num
    rw [e]; apply Real.log_le_log (by positivity); nlinarith
  have h1 := mul_nonneg ha hC4
  have h2 := mul_le_mul_of_nonneg_left hC42 ha
  linarith
/-- Strong coupling: excited eigenvalues l i <= S * m i and top eigenvalue l0 >= 1 bound the excited weight. -/
theorem excited {ι : Type} (s : Finset ι) (l m : ι → ℝ) (S l0 : ℝ) (t : ℕ) (hl0 : 1 ≤ l0)
    (h0 : ∀ i ∈ s, 0 ≤ l i) (h : ∀ i ∈ s, l i ≤ S * m i) :
    ∑ i ∈ s, (l i / l0)^t ≤ S^t * ∑ i ∈ s, (m i)^t := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (div_nonneg (h0 i hi) (by linarith)) ((div_le_self (h0 i hi) hl0).trans (h i hi)) t
/-- Flow: if V shrinks by a fixed factor q < 1 at each doubling, it falls below any threshold after finitely many. -/
theorem reach {q th : ℝ} (V : ℕ → ℝ) (hq0 : 0 ≤ q) (hq : q < 1) (hth : 0 < th)
    (hV : 0 ≤ V 0) (step : ∀ k, V (k+1) ≤ q * V k) : ∃ k, V k ≤ th := by
  have b : ∀ k, V k ≤ q^k * V 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => calc V (k+1) ≤ q * V k := step k
        _ ≤ q * (q^k * V 0) := mul_le_mul_of_nonneg_left ih hq0
        _ = _ := by ring
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hth (by linarith : (0:ℝ) < V 0 + 1)) hq
  refine ⟨k, (b k).trans ?_⟩
  rw [lt_div_iff₀ (by linarith)] at hk
  nlinarith [pow_nonneg hq0 k]
end Sharp
#print axioms Sharp.widen
#print axioms Sharp.excited
#print axioms Sharp.reach
