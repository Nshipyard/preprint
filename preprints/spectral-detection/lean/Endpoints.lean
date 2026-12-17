import Gapless
import Visibility

/-! Exact-data exceptions, the equality support, and the removable zero endpoint. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Detection
variable {N : ℕ} {μ ν : Measure ℝ} {a r s η : ℝ}

theorem rigid (h : Law μ a r) (he : moment μ 2 = (moment μ 1)^2) :
    ∀ᵐ x ∂μ, x = moment μ 1 := by
  letI := h.1
  let b := moment μ 1
  have hi (k : ℕ) := law_integral h (f := fun x => x^k) (by fun_prop)
  have hi1 := (hi 1).const_mul (2*b)
  have hd : Integrable (fun x : ℝ => x^2-2*b*x^1) μ := (hi 2).sub hi1
  have hh : (∫ x, x^2-2*b*x^1+b^2 ∂μ) = 0 := by
    rw [integral_add hd (integrable_const _), integral_sub (hi 2) hi1,
      integral_const_mul, integral_const,probReal_univ, one_smul]
    change moment μ 2 - 2*b*moment μ 1 + b^2 = 0
    rw [he]; unfold b;ring
  have hi' : Integrable (fun x : ℝ => x^2-2*b*x^1+b^2) μ := hd.add (integrable_const _)
  have eq := (integral_eq_zero_iff_of_nonneg
    (show 0 ≤ (fun x : ℝ => x^2-2*b*x^1+b^2) from fun x => by
      change (0:ℝ) ≤ x^2-2*b*x^1+b^2
      nlinarith [sq_nonneg (x-b)]) hi').mp hh
  filter_upwards [eq] with x hx
  change x^2-2*b*x^1+b^2 = 0 at hx
  change x = b
  nlinarith [sq_nonneg (x-b)]

theorem equality_support (hN : 0 < N) (har : a < r) (hrs : r < s)
    (hμ : Law μ a r) (hν : Law ν a 1) (he : ∀ k ≤ N, moment μ k = moment ν k)
    (ht : ν.real (Icc s 1) = 2/(1+(detector a r N).eval s)) :
    ∀ᵐ x ∂ν, x ≤ s := by
  letI := hμ.1
  letI := hν.1
  let P := detector a r N
  let F := (Icc s 1).indicator (1 : ℝ → ℝ)
  have hi : Integrable F ν := (integrable_const (1:ℝ)).indicator measurableSet_Icc
  have aeq : ∫ x, F x ∂ν = ν.real (Icc s 1) := integral_indicator_one measurableSet_Icc
  have hp : 1 < P.eval s := detector_gt hN har hrs
  have hb : (∫ x, P.eval x ∂ν) ≤ 1 := by
    have hm : (∫ x, P.eval x ∂μ) ≤ ∫ _ : ℝ, (1:ℝ) ∂μ := by
      apply integral_mono_ae (law_integral hμ P.continuous) (integrable_const _)
      filter_upwards [hμ.2] with x hx
      exact (abs_le.mp (detector_abs N har hx)).2
    rw [poly_integral hμ P (detector_degree a r N),integral_const,probReal_univ,one_smul] at hm
    rw [poly_integral hν P (detector_degree a r N)]
    apply le_trans _ hm
    exact le_of_eq (Finset.sum_congr rfl (fun k hk => by
      rw [he k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]))
  let f := fun x => P.eval x - ((1+P.eval s)*F x-1)
  have hl : 0 ≤ᵐ[ν] f := by
    filter_upwards [hν.2] with x hx
    change 0 ≤ P.eval x - ((1+P.eval s)*F x-1)
    unfold F
    by_cases h : x ∈ Icc s 1
    · rw [indicator_of_mem h,Pi.one_apply]
      have H : P.eval s ≤ P.eval x := (detector_mono hN har).monotoneOn hrs.le
        (hrs.le.trans h.1) h.1
      linarith
    · rw [indicator_of_notMem h]
      rcases lt_or_ge r x with hrx|hrx
      · linarith [show 1 < P.eval x from detector_gt hN har hrx]
      · linarith [(abs_le.mp (show |P.eval x| ≤ 1 from detector_abs N har ⟨hx.1,hrx⟩)).1]
  have H := law_integral hν P.continuous
  have G : Integrable (fun x => (1+P.eval s)*F x-1) ν := (hi.const_mul (1+P.eval s)).sub (integrable_const (1:ℝ))
  have zero : (∫ x, f x ∂ν) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hl)
    unfold f
    rw [integral_sub H G,integral_sub (hi.const_mul _) (integrable_const _),
      integral_const_mul,aeq,integral_const,probReal_univ,one_smul]
    have hv : ν.real (Icc s 1)*(1+P.eval s) = 2 :=
      (eq_div_iff (by linarith : 1+P.eval s ≠ 0)).mp ht
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg_ae hl (H.sub G)).mp zero
  filter_upwards [hz,hν.2] with x hx hx'
  by_contra! hx0
  change P.eval x - ((1+P.eval s)*F x-1) = 0 at hx
  unfold F at hx
  rw [indicator_of_mem (show x ∈ Icc s 1 from ⟨hx0.le,hx'.2⟩),Pi.one_apply] at hx
  have hlt : P.eval s < P.eval x := detector_mono hN har hrs.le (hrs.trans hx0).le hx0
  linarith

theorem avoid_zero (hN : 0 < N) (hr : 0 < r) (hrs : r < s) (hs : s < 1)
    (hη : 0 < η) (hb : η < 2/(1+(detector 0 r N).eval s)) :
    ∃ a > (0:ℝ), ∃ μ ν : Measure ℝ, Law μ a r ∧ Law ν a 1 ∧ ApproachesOne ν ∧
      η ≤ ν.real (Icc s 1) ∧ ∀ k ≤ N, moment μ k = moment ν k := by
  let F (x : ℝ) := 2/(1 + (detector x r N).eval s)
  have hc : ContinuousAt F 0 := by
    have h : ContinuousAt (fun x : ℝ => (detector x r N).eval s) 0 := by
      simp only [detector_eval]
      apply (Polynomial.continuous (Polynomial.Chebyshev.T ℝ (N : ℤ))).continuousAt.comp (f := fun x : ℝ => (2*s-x-r)/ (r-x))
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hr.ne')
    exact continuousAt_const.div (continuousAt_const.add h) (by linarith [detector_gt hN hr hrs])
  have hg : ∀ᶠ x in 𝓝[>] (0:ℝ), η < F x ∧ x < r :=
    ((hc.eventually (lt_mem_nhds hb)).and (gt_mem_nhds hr)).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,hx',hxr⟩ := (Filter.Eventually.and
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin) hg).exists
  exact ⟨x,hx,gapless_match hN hxr hrs hs hη hx'⟩

#print axioms rigid
#print axioms equality_support
#print axioms avoid_zero
end Detection
