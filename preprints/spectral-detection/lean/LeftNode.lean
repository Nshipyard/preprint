import NodeRows
import Sharp

/-! For the nonnegative Chebyshev grid the zeroth node controls every raw
moment error direction. Its condition is one affine inequality. -/

noncomputable section
open Polynomial Finset
namespace Detection
variable {N : ℕ} {a r s : ℝ} {e : ℕ → ℝ}

private theorem left_interp (hN : 0 < N) (har : a < r) :
    (∑ i, C ((detector a r N).eval (node a r N i)) *
      Lagrange.basis univ (node a r N) i) = detector a r N := by
  have hd : (detector a r N).degree < ↑(univ : Finset (Fin (N+1))).card := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le (detector_degree a r N)
  have eq := (Lagrange.eq_interpolate (node_mono hN har).injective.injOn hd).symm
  rw [Lagrange.interpolate_apply] at eq
  exact eq

private theorem sign_sq (n : ℕ) : ((-1:ℝ)^n)^2 = 1 := by
  rw [← pow_mul, mul_comm n, pow_mul]
  norm_num

private def lev (a r s : ℝ) (N : ℕ) (i : Fin (N+1)) :=
  (detector a r N).eval (node a r N i) * (Lagrange.basis univ (node a r N) i).eval s

private theorem lev_sum (hN : 0 < N) (har : a < r) (s : ℝ) :
    ∑ i, lev a r s N i = (detector a r N).eval s := by
  have h := congrArg (eval s) (left_interp hN har)
  simpa only [eval_finsetSum, eval_mul, eval_C, lev] using h

private theorem signed_coeff (hN : 0 < N) (har : a < r) (hrs : r < s) (k : ℕ) :
    (detector a r N).coeff k * (-1:ℝ)^(N+k) =
      ∑ i, lev a r s N i * (nodeRow (node a r N) s i).coeff k := by
  have h := congrArg (fun p : ℝ[X] => p.coeff k) (left_interp hN har)
  simp only [finsetSum_coeff, coeff_C_mul] at h
  rw [← h, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have hs (j : Fin (N+1)) := ((node_mem har j).2.trans_lt hrs)
  rw [nodeRow_coeff hs]
  unfold lev
  linear_combination ((detector a r N).eval (node a r N i) *
    (Lagrange.basis univ (node a r N) i).eval s *
    (nodeRow (node a r N) s i).coeff k) * sign_sq (N+k)

theorem detector_coeff_alternates (hN : 0 < N) (ha : 0 ≤ a) (har : a < r)
    {k : ℕ} (hk : k ≤ N) : 0 < (detector a r N).coeff k * (-1:ℝ)^(N+k) := by
  have hrs : r < r+1 := by linarith
  have hs (j : Fin (N+1)) := ((node_mem har j).2.trans_lt hrs)
  have hv (j : Fin (N+1)) := ha.trans (node_mem har j).1
  rw [signed_coeff hN har hrs]
  refine sum_pos' (fun i _ => mul_nonneg (basis_pos hN har hrs i).le
    (nodeRow_nonneg hv hs i k)) ⟨0,mem_univ _,?_⟩
  exact mul_pos (basis_pos hN har hrs _) (nodeRow_pos (node_mono hN har) hv hs hk)

theorem detector_coeff_ne_zero (hN : 0 < N) (ha : 0 ≤ a) (har : a < r)
    {k : ℕ} (hk : k ≤ N) : (detector a r N).coeff k ≠ 0 :=
  left_ne_zero_of_mul (detector_coeff_alternates hN ha har hk).ne'

def leftPrice (a r s : ℝ) (N k : ℕ) :=
  (1+(detector a r N).eval s) * (nodeRow (node a r N) s 0).coeff k -
    |(detector a r N).coeff k|

theorem leftPrice_pos (hN : 0 < N) (ha : 0 ≤ a) (har : a < r) (hrs : r < s)
    {k : ℕ} (hk : k ≤ N) : 0 < leftPrice a r s N k := by
  have hs (j : Fin (N+1)) := ((node_mem har j).2.trans_lt hrs)
  have hv (j : Fin (N+1)) := ha.trans (node_mem har j).1
  have hp := nodeRow_pos (node_mono hN har) hv hs hk
  have hle : |(detector a r N).coeff k| ≤
      (detector a r N).eval s * (nodeRow (node a r N) s 0).coeff k := by
    have he : |(detector a r N).coeff k| =
        (detector a r N).coeff k * (-1:ℝ)^(N+k) := by
      conv => rhs; rw [← abs_of_pos (detector_coeff_alternates hN ha har hk)]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    rw [he, signed_coeff hN har hrs, ← lev_sum hN har, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (nodeRow_antitone (node_mono hN har) hv hs k (Fin.zero_le i)) (basis_pos hN har hrs i).le
  unfold leftPrice
  linarith

private theorem debit_times_sign (hN : 0 < N) (ha : 0 ≤ a) (har : a < r)
    {k : ℕ} (hk : k ≤ N) (e : ℕ → ℝ) :
    debit (detector a r N) e k * (-1:ℝ)^(N+k) = 2 * e k := by
  have hp := detector_coeff_alternates hN ha har hk
  unfold debit
  rcases sq_eq_one_iff.mp (sign_sq (N+k)) with h|h
  · rw [h, mul_one] at hp
    rw [h, mul_one, if_pos hp.le]
  · rw [h, mul_neg_one] at hp
    rw [h, mul_neg_one, if_neg (not_le_of_gt (neg_pos.mp hp)), neg_neg]

private def rowError (a r s : ℝ) (N : ℕ) (e : ℕ → ℝ) (i : Fin (N+1)) :=
  ∑ k ∈ range (N+1), e k * (nodeRow (node a r N) s i).coeff k

private theorem normalized_weight (hN : 0 < N) (ha : 0 ≤ a) (har : a < r)
    (hrs : r < s) (e : ℕ → ℝ) (i : Fin (N+1)) :
    (detector a r N).eval (node a r N i) *
      weight (node a r N) s (threshold a r s N e) (debit (detector a r N) e) i =
      lev a r s N i * (threshold a r s N e - 2 * rowError a r s N e i) := by
  have hs (j : Fin (N+1)) := ((node_mem har j).2.trans_lt hrs)
  have hl : loss N (debit (detector a r N) e) (Lagrange.basis univ (node a r N) i) =
      (Lagrange.basis univ (node a r N) i).eval s * (2 * rowError a r s N e i) := by
    unfold loss rowError
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [nodeRow_coeff hs]
    linear_combination ((Lagrange.basis univ (node a r N) i).eval s *
      (nodeRow (node a r N) s i).coeff k) *
      debit_times_sign hN ha har (Nat.le_of_lt_succ (mem_range.mp hk)) e
  unfold lev weight
  rw [hl]
  ring

private theorem sign_iff_row (hN : 0 < N) (ha : 0 ≤ a) (har : a < r)
    (hrs : r < s) (he : ∀ k ≤ N, 0 ≤ e k) :
    SignOK a r s N e ↔ 2 * rowError a r s N e 0 ≤ threshold a r s N e := by
  have hs (j : Fin (N+1)) := ((node_mem har j).2.trans_lt hrs)
  have hv (j : Fin (N+1)) := ha.trans (node_mem har j).1
  constructor
  · intro hok
    have hw := hok 0
    rw [normalized_weight hN ha har hrs] at hw
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hw (basis_pos hN har hrs _))
  · intro h i
    rw [normalized_weight hN ha har hrs]
    apply mul_nonneg (basis_pos hN har hrs i).le
    apply sub_nonneg.mpr
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) h
    exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (nodeRow_antitone (node_mono hN har) hv hs k (Fin.zero_le i))
      (he k (Nat.le_of_lt_succ (mem_range.mp hk)))

/-- The N+1 interpolation sign tests are equivalent to one raw-error inequality. -/
theorem left_node_iff (hN : 0 < N) (ha : 0 ≤ a) (har : a < r)
    (hrs : r < s) (he : ∀ k ≤ N, 0 ≤ e k) :
    SignOK a r s N e ↔ ∑ k ∈ range (N+1), e k * leftPrice a r s N k ≤ 1 := by
  have hd : 0 < 1 + (detector a r N).eval s := by linarith [detector_gt hN har hrs]
  have cost : ∑ k ∈ range (N+1), e k * leftPrice a r s N k =
      (1 + (detector a r N).eval s) * rowError a r s N e 0 - budget N (detector a r N) e := by
    unfold rowError budget
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    unfold leftPrice
    ring
  rw [sign_iff_row hN ha har hrs he, threshold, le_div_iff₀ hd, cost]
  constructor <;> intro h <;> linarith

theorem sharp_left_node (hN : 0 < N) (ha : 0 ≤ a) (har : a < r)
    (hrs : r < s) (hs : s ≤ 1) (ez : e 0 = 0) (he : ∀ k ≤ N, 0 ≤ e k)
    (h : ∑ k ∈ range (N+1), e k * leftPrice a r s N k ≤ 1) :
    IsGreatest {t | Feasible a r s N e t} (threshold a r s N e) :=
  sharp_noisy hN har hrs hs ez he ((left_node_iff hN ha har hrs he).mpr h)

#print axioms detector_coeff_alternates
#print axioms detector_coeff_ne_zero
#print axioms leftPrice_pos
#print axioms left_node_iff
#print axioms sharp_left_node
end Detection
