import Matching
import Laws
import Extrema

/-! Exact optimization over pairs of probability measures, no finite-support
assumption on the input. Error bounds are on raw moments including e 0 = 0. -/
noncomputable section
open MeasureTheory Polynomial Finset
namespace Detection
variable {a r s h : ℝ} {N : ℕ} {e : ℕ → ℝ}

def threshold (a r s : ℝ) (N : ℕ) (e : ℕ → ℝ) :=
  (2 + 2 * budget N (detector a r N) e) / (1 + (detector a r N).eval s)

def SignOK (a r s : ℝ) (N : ℕ) (e : ℕ → ℝ) : Prop :=
  ∀ i, 0 ≤ (detector a r N).eval (node a r N i) *
    weight (node a r N) s (threshold a r s N e) (debit (detector a r N) e) i

theorem necessary (hN : 0 < N) (har : a < r) (hrs : r < s)
    (hf : Feasible a r s N e h) : h ≤ threshold a r s N e := by
  obtain ⟨μ, ν, hμ, hν, ⟨y,hy⟩, rfl⟩ := hf
  letI := hμ.1
  let P := detector a r N
  have hu : (∫ x, P.eval x ∂μ) ≤ 1 := by
    have hh : (∫ x, P.eval x ∂μ) ≤ ∫ _ : ℝ, (1:ℝ) ∂μ := by
      apply integral_mono_ae (law_integral hμ P.continuous) (integrable_const _)
      filter_upwards [hμ.2] with x hx
      exact (abs_le.mp (detector_abs N har hx)).2
    simpa using hh
  have hv := outer_bound hν P (fun _ hx => detector_abs N har hx)
    (fun x hx => by
      rcases hx.eq_or_lt with eq|lt
      · subst x
        rw [show P = detector a r N from rfl, detector_cosh N har le_rfl]
        exact Real.one_le_cosh _
      · exact (detector_gt hN har lt).le)
    (fun x hx => (detector_mono hN har).monotoneOn hrs.le (hrs.le.trans hx) hx)
  apply upper _ _ _ _ _ (detector_gt hN har hrs) hu hv
  rw [poly_integral hν P (detector_degree a r N), poly_integral hμ P (detector_degree a r N)]
  unfold budget
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro k hk
  obtain ⟨ha,hb⟩ := hy k (Nat.le_of_lt_succ (mem_range.mp hk))
  have u := abs_le.mp ha
  have v := abs_le.mp hb
  change P.coeff k * _ - P.coeff k * _ ≤ 2 * (e k * |P.coeff k|)
  rcases le_total 0 (P.coeff k) with hp|hp
  · rw [abs_of_nonneg hp]
    nlinarith [mul_le_mul_of_nonneg_left
      (show moment ν k - moment μ k ≤ 2*e k by linarith) hp]
  · rw [abs_of_nonpos hp]
    nlinarith [mul_le_mul_of_nonpos_left
      (show -(2*e k) ≤ moment ν k - moment μ k by linarith) hp]

theorem sufficient (hN : 0 < N) (har : a < r) (hrs : r < s) (hs : s ≤ 1)
    (ez : e 0 = 0) (he : ∀ k ≤ N, 0 ≤ e k) (hok : SignOK a r s N e) :
    Feasible a r s N e (threshold a r s N e) := by
  let P := detector a r N
  let v := node a r N
  let t := threshold a r s N e
  let g := debit P e
  let w := weight v s t g
  have hd : 1 < P.eval s := detector_gt hN har hrs
  have den : 0 < 1 + P.eval s := by linarith
  have ht : 0 ≤ t := by
    have hb : 0 ≤ budget N P e := sum_nonneg fun k hk =>
      mul_nonneg (he k (Nat.le_of_lt_succ (mem_range.mp hk))) (abs_nonneg _)
    exact div_nonneg (by linarith : 0 ≤ 2+2*budget N P e) den.le
  have hsign (i) : P.eval (v i) * w i = |w i| := by
    have hi : 0 ≤ P.eval (v i) * w i := hok i
    have hi' : |P.eval (v i)| = 1 := by
      change |(detector a r N).eval (node a r N i)| = 1
      rw [detector_node hN har, abs_pow, abs_neg, abs_one, one_pow]
    calc
      _ = |P.eval (v i) * w i| := (abs_of_nonneg hi).symm
      _ = _ := by rw [abs_mul, hi', one_mul]
  have hv : StrictMono v := node_mono hN har
  have tot := totals hv s t P (detector_degree a r N) e ez hsign
  obtain ⟨pn,pp,nn,_⟩ := split w t (P.eval s) (budget N P e) ht
    (div_mul_cancel₀ _ den.ne') tot.1 tot.2
  let μ := discrete v (fun i => pos (w i)) a 0
  let ν := discrete v (fun i => neg (w i)) s t
  have hm (i) : v i ∈ Set.Icc a r := node_mem har i
  have hμ : Law μ a r := discrete_law hm (fun i => (pn i).1) ⟨le_rfl,har.le⟩
    le_rfl (by simpa using pp)
  have hν : Law ν a 1 := discrete_law
    (fun i => ⟨(hm i).1, (hm i).2.trans (hrs.le.trans hs)⟩)
    (fun i => (pn i).2) ⟨har.le.trans hrs.le,hs⟩ ht nn
  refine ⟨μ, ν, hμ, hν, ?_, ?_⟩
  · refine ⟨fun k => (moment μ k + moment ν k)/2, fun k hk => midpoint _ _ _ ?_⟩
    have eq := matchMoment w (fun i => (v i)^k) t (s^k) (g k) (moments hv s t g k hk)
    have diff : moment ν k - moment μ k = g k := by
      unfold moment μ ν
      rw [discrete_test _ _ _ _ (fun i => (pn i).2) ht,
        discrete_test _ _ _ _ (fun i => (pn i).1) le_rfl, zero_mul, add_zero]
      exact eq
    rw [abs_sub_comm, diff]
    have nonneg : 0 ≤ 2*e k := by linarith [he k hk]
    unfold g debit
    split <;> simp [abs_of_nonneg nonneg]
  · letI := hν.1
    rw [← integral_indicator_one measurableSet_Icc]
    unfold ν
    rw [discrete_test _ _ _ _ (fun i => (pn i).2) ht]
    have out (i) : v i ∉ Set.Icc s 1 := fun h => (not_le.mpr hrs) (h.1.trans (hm i).2)
    simp [Set.indicator_of_notMem (out _), Set.indicator_of_mem (show s ∈ Set.Icc s 1 from ⟨le_rfl,hs⟩), t]

theorem sharp_noisy (hN : 0 < N) (har : a < r) (hrs : r < s) (hs : s ≤ 1)
    (ez : e 0 = 0) (he : ∀ k ≤ N, 0 ≤ e k) (hok : SignOK a r s N e) :
    IsGreatest {h | Feasible a r s N e h} (threshold a r s N e) :=
  ⟨sufficient hN har hrs hs ez he hok, fun _ hf => necessary hN har hrs hf⟩

theorem sharp_exact (hN : 0 < N) (har : a < r) (hrs : r < s) (hs : s ≤ 1) :
    IsGreatest {h | Feasible a r s N (fun _ => 0) h} (2/(1+(detector a r N).eval s)) := by
  have ht : threshold a r s N (fun _ => 0) = 2/(1+(detector a r N).eval s) := by
    simp [threshold, budget]
  rw [← ht]
  apply sharp_noisy hN har hrs hs rfl (fun _ _ => le_rfl)
  intro i
  have hpos : 0 < threshold a r s N (fun _ => 0) := by
    rw [ht]
    exact div_pos (by norm_num) (by linarith [detector_gt hN har hrs])
  have hi := mul_pos hpos (basis_pos hN har hrs i)
  simp only [weight, loss, debit, mul_zero, neg_zero, ite_self, zero_mul, sum_const_zero, sub_zero]
  rw [mul_left_comm]
  exact hi.le

#print axioms sharp_exact
#print axioms sharp_noisy
end Detection
