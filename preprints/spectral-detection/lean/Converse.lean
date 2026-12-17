import Sharp

/-! Equality in the noisy upper bound. The first step only needs the
nonvanishing of the detector coefficients. No atomicity assumption is made. -/
noncomputable section
open MeasureTheory Polynomial Finset
namespace Detection
variable {a r s : ℝ} {N : ℕ} {e : ℕ → ℝ} {μ ν : Measure ℝ}

theorem detector_contact (hN : 0 < N) (har : a < r) {x : ℝ}
    (h : |(detector a r N).eval x| = 1) : ∃ i, x = node a r N i := by
  rw [detector_eval] at h
  obtain ⟨k,hk,H⟩ := (Chebyshev.abs_eval_T_real_eq_one_iff hN.ne' _).mp h
  refine ⟨⟨N-k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, ?_⟩
  unfold node
  simp only [Nat.sub_sub_self hk, Chebyshev.node]
  have hh := (div_eq_iff (sub_ne_zero.mpr har.ne')).mp H
  linarith

/-- All nonconstant error constraints saturate, with a fixed orientation.
The two laws must live on opposite contact sets, apart from the tail at s. -/
theorem saturation (hN : 0 < N) (har : a < r) (hrs : r < s)
    (hc : ∀ k ≤ N, (detector a r N).coeff k ≠ 0)
    (hμ : Law μ a r) (hν : Law ν a 1) (hs : Shared μ ν N e)
    (ht : ν.real (Set.Icc s 1) = threshold a r s N e) :
    (∀ k ≤ N, moment ν k - moment μ k = debit (detector a r N) e k) ∧
    (∀ᵐ x ∂μ, (detector a r N).eval x = 1) ∧
    (∀ᵐ x ∂ν, if x ∈ Set.Icc s 1 then x = s else (detector a r N).eval x = -1) := by
  classical
  letI := hμ.1
  letI := hν.1
  let P := detector a r N
  let F := (Set.Icc s 1).indicator (1 : ℝ → ℝ)
  let u := ∫ x, P.eval x ∂μ
  let v := ∫ x, P.eval x ∂ν
  have iμ := law_integral hμ P.continuous
  have iν := law_integral hν P.continuous
  have hi : Integrable F ν := (integrable_const (1:ℝ)).indicator measurableSet_Icc
  have lo : ∀ᵐ x ∂ν, (1+P.eval s)*F x-1 ≤ P.eval x := by
    filter_upwards [hν.2] with x hx
    unfold F
    by_cases h : x ∈ Set.Icc s 1
    · rw [Set.indicator_of_mem h, Pi.one_apply]
      have H : P.eval s ≤ P.eval x := (detector_mono hN har).monotoneOn hrs.le
        (hrs.le.trans h.1) h.1
      linarith
    · rw [Set.indicator_of_notMem h]
      rcases lt_or_ge r x with hrx|hrx
      · linarith [show 1 < P.eval x from detector_gt hN har hrx]
      · linarith [(abs_le.mp (show |P.eval x| ≤ 1 from detector_abs N har ⟨hx.1,hrx⟩)).1]
  have up : ∀ᵐ x ∂μ, P.eval x ≤ 1 :=
    hμ.2.mono fun _ hx => (abs_le.mp (detector_abs N har hx)).2
  have hI : Integrable (fun x => (1+P.eval s)*F x-1) ν :=
    (hi.const_mul _).sub (integrable_const (1:ℝ))
  have hF : ∫ x, F x ∂ν = ν.real (Set.Icc s 1) := integral_indicator_one measurableSet_Icc
  have hden : 0 < 1+P.eval s := by linarith [show 1 < P.eval s from detector_gt hN har hrs]
  have hL : (∫ x, (1+P.eval s)*F x-1 ∂ν) = 1+2*budget N P e := by
    rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, hF,
      integral_const, probReal_univ, one_smul, ht]
    change (1+P.eval s) * ((2+2*budget N P e)/(1+P.eval s))-1 = _
    rw [mul_div_cancel₀ _ hden.ne']
    ring
  have hv : 1+2*budget N P e ≤ v := hL ▸ integral_mono_ae hI iν lo
  have huu : u ≤ 1 := by
    have hh : u ≤ ∫ _ : ℝ, (1:ℝ) ∂μ := integral_mono_ae iμ (integrable_const _) up
    simpa using hh
  obtain ⟨y,hy⟩ := hs
  let d := fun k => moment ν k - moment μ k
  have heq : v-u = ∑ k ∈ range (N+1), P.coeff k * d k := by
    unfold u v d
    rw [poly_integral hν P (detector_degree a r N), poly_integral hμ P (detector_degree a r N)]
    simp only [mul_sub, sum_sub_distrib]
  have hb (k) (hk : k ∈ range (N+1)) :
      P.coeff k * d k ≤ debit P e k * P.coeff k := by
    obtain ⟨hm,hn⟩ := hy k (Nat.le_of_lt_succ (mem_range.mp hk))
    obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
    obtain ⟨hn₁,hn₂⟩ := abs_le.mp hn
    rw [mul_comm]
    unfold debit d
    split
    · exact mul_le_mul_of_nonneg_right (by linarith) (by assumption)
    · exact mul_le_mul_of_nonpos_right (by linarith) (by exact le_of_not_ge ‹_›)
  have hvu : v-u ≤ 2*budget N P e := by
    rw [heq, ← budget_eq]
    exact sum_le_sum hb
  refine ⟨?_,?_,?_⟩
  · intro k hk
    have eq : (∑ k ∈ range (N+1), P.coeff k * d k) =
        ∑ k ∈ range (N+1), debit P e k * P.coeff k := by
      change _ = loss N (debit P e) P
      rw [← heq, budget_eq]
      linarith
    have ei := (sum_eq_sum_iff_of_le hb).mp eq k (mem_range.mpr (Nat.lt_succ_of_le hk))
    rw [mul_comm] at ei
    exact mul_right_cancel₀ (hc k hk) ei
  · have hz : (∫ x, (1:ℝ)-P.eval x ∂μ) = 0 := by
      rw [integral_sub (integrable_const _) iμ, integral_const, probReal_univ, one_smul]
      change 1-u=0
      linarith
    have hn : 0 ≤ᵐ[μ] (fun x => (1:ℝ)-P.eval x) := up.mono fun _ hx => sub_nonneg.mpr hx
    have ha := (integral_eq_zero_iff_of_nonneg_ae hn ((integrable_const _).sub iμ)).mp hz
    exact ha.mono fun _ hx => (sub_eq_zero.mp hx).symm
  · have hz : (∫ x, P.eval x-((1+P.eval s)*F x-1) ∂ν) = 0 := by
      rw [integral_sub iν hI, hL]
      change v-(1+2*budget N P e)=0
      linarith
    have hn : 0 ≤ᵐ[ν] (fun x => P.eval x-((1+P.eval s)*F x-1)) :=
      lo.mono fun _ hx => sub_nonneg.mpr hx
    have ha := (integral_eq_zero_iff_of_nonneg_ae hn (iν.sub hI)).mp hz
    filter_upwards [ha] with x hx
    change P.eval x-((1+P.eval s)*F x-1)=0 at hx
    unfold F at hx
    split
    · rename_i h
      rw [Set.indicator_of_mem h, Pi.one_apply] at hx
      exact (detector_mono hN har).injOn (hrs.le.trans h.1) hrs.le
        (show P.eval x=P.eval s by linarith)
    · rename_i h
      rw [Set.indicator_of_notMem h] at hx
      change P.eval x = -1
      linarith

#print axioms detector_contact
#print axioms saturation
end Detection
