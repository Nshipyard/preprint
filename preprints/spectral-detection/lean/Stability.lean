import Sharp

/-! The sign region really contains a neighborhood of the zero error vector.
Only the first N + 1 coordinates enter. -/
noncomputable section
open Polynomial Filter Finset Topology
namespace Detection
variable {a r s : ℝ} {N : ℕ}

theorem threshold_continuous (a r s : ℝ) (N : ℕ) :
    Continuous (threshold a r s N) := by
  unfold threshold budget
  fun_prop

theorem stable (hN : 0 < N) (har : a < r) (hrs : r < s) :
    ∀ᶠ e in 𝓝 (0 : ℕ → ℝ), SignOK a r s N e ∧ threshold a r s N e < 1 := by
  have ht : threshold a r s N 0 = 2/(1+(detector a r N).eval s) := by
    simp [threshold, budget]
  have hd := detector_gt hN har hrs
  have hp : 0 < 1+(detector a r N).eval s := by linarith
  have hpos : 0 < threshold a r s N 0 := ht.symm ▸ div_pos (by norm_num) hp
  have hlt : threshold a r s N 0 < 1 := by rw [ht, div_lt_iff₀ hp]; linarith
  apply Eventually.and _ ((threshold_continuous a r s N).continuousAt.eventually
    (gt_mem_nhds hlt))
  unfold SignOK
  apply eventually_all.mpr
  intro i
  let P := detector a r N
  let v := node a r N
  let F (e : ℕ → ℝ) := P.eval (v i) * weight v s (threshold a r s N e) (debit P e) i
  have hcf : Continuous F := by
    have hcd (k : ℕ) : Continuous (fun e : ℕ → ℝ => debit P e k) := by
      by_cases hk : 0 ≤ P.coeff k
      · simp only [debit, if_pos hk]
        fun_prop
      · simp only [debit, if_neg hk]
        fun_prop
    have hct := threshold_continuous a r s N
    unfold F weight loss
    apply continuous_const.mul
    apply Continuous.sub (hct.mul continuous_const)
    exact continuous_finsetSum _ fun k _ => (hcd k).mul continuous_const
  have hf : 0 < F 0 := by
    simp only [F, weight, loss, debit, Pi.zero_apply, mul_zero, neg_zero, ite_self,
      zero_mul, sum_const_zero, sub_zero]
    rw [mul_left_comm]
    exact mul_pos hpos (basis_pos hN har hrs i)
  exact (hcf.continuousAt.eventually (lt_mem_nhds hf)).mono fun _ hu => le_of_lt hu

theorem sharp_near_zero (hN : 0 < N) (har : a < r) (hrs : r < s) (hs : s ≤ 1) :
    ∀ᶠ e in 𝓝 (0 : ℕ → ℝ), e 0 = 0 → (∀ k ≤ N, 0 ≤ e k) →
      IsGreatest {h | Feasible a r s N e h} (threshold a r s N e) := by
  filter_upwards [stable hN har hrs] with e he
  exact fun ez hn => sharp_noisy hN har hrs hs ez hn he.1
#print axioms stable
#print axioms sharp_near_zero
end Detection
