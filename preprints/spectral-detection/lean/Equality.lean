import Converse

/-! The extremal probability laws are uniquely determined, on all
measurable sets, by the signed interpolation weights. -/
noncomputable section
open MeasureTheory Polynomial Finset
namespace Detection
variable {a r s : ℝ} {N : ℕ} {e : ℕ → ℝ} {μ ν : Measure ℝ}

theorem equality_pairing (hN : 0 < N) (har : a < r) (hrs : r < s)
    (hc : ∀ k ≤ N, (detector a r N).coeff k ≠ 0)
    (hμ : Law μ a r) (hν : Law ν a 1) (hs : Shared μ ν N e)
    (ht : ν.real (Set.Icc s 1) = threshold a r s N e)
    (f : ℝ → ℝ) (_hi : Integrable f μ) (hj : Integrable f ν) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) =
      (∑ i, weight (node a r N) s (threshold a r s N e) (debit (detector a r N) e) i *
        f (node a r N i)) - threshold a r s N e * f s := by
  classical
  letI := hν.1
  let v := node a r N
  let P := detector a r N
  let t := threshold a r s N e
  let g := debit P e
  let Q := Lagrange.interpolate univ v (fun i => f (v i))
  have hv : StrictMono v := node_mono hN har
  have hq : Q.natDegree ≤ N := by
    apply natDegree_le_iff_degree_le.mpr
    simpa [Q] using (Lagrange.degree_interpolate_le (fun i => f (v i)) hv.injective.injOn
      (s := univ))
  have hval (i) : Q.eval (v i) = f (v i) :=
    Lagrange.eval_interpolate_at_node _ hv.injective.injOn (mem_univ i)
  have hgrid {x : ℝ} (hx : |P.eval x| = 1) : Q.eval x = f x := by
    obtain ⟨i,rfl⟩ := detector_contact hN har hx
    exact hval i
  obtain ⟨hd,hu,hw⟩ := saturation hN har hrs hc hμ hν hs ht
  have hu' : ∫ x, Q.eval x ∂μ = ∫ x, f x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    exact hgrid (by rw [show P.eval x = 1 from hx, abs_one])
  let F := (Set.Icc s 1).indicator (1 : ℝ → ℝ)
  have hI : Integrable F ν := (integrable_const (1:ℝ)).indicator measurableSet_Icc
  have hF : ∫ x, F x ∂ν = t := (integral_indicator_one measurableSet_Icc).trans ht
  have hw' : (∫ x, Q.eval x ∂ν) = (∫ x, f x ∂ν) + (Q.eval s - f s) * t := by
    rw [← hF, ← integral_const_mul, ← integral_add hj (hI.const_mul _)]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    change Q.eval x = f x + (Q.eval s - f s) * F x
    unfold F
    by_cases h : x ∈ Set.Icc s 1
    · rw [if_pos h] at hx
      rw [Set.indicator_of_mem h, Pi.one_apply, hx]
      ring
    · rw [if_neg h] at hx
      rw [Set.indicator_of_notMem h, mul_zero, add_zero]
      exact hgrid (by rw [show P.eval x = -1 from hx, abs_neg, abs_one])
  have gap : (∫ x, Q.eval x ∂ν) - (∫ x, Q.eval x ∂μ) = loss N g Q := by
    rw [poly_integral hν Q hq, poly_integral hμ Q hq, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [← mul_sub, hd k (Nat.le_of_lt_succ (mem_range.mp hk)), mul_comm]
  have he := interpolation hv s t g Q hq
  simp only [hval] at he
  rw [hw', hu'] at gap
  change _ = (∑ i, weight v s t g i * f (v i)) - t * f s
  rw [he]
  linarith

theorem equality_sets (hN : 0 < N) (har : a < r) (hrs : r < s)
    (hc : ∀ k ≤ N, (detector a r N).coeff k ≠ 0)
    (hμ : Law μ a r) (hν : Law ν a 1) (hs : Shared μ ν N e)
    (ht : ν.real (Set.Icc s 1) = threshold a r s N e) (B : Set ℝ) (hb : MeasurableSet B) :
    μ.real B - ν.real B =
      (∑ i, weight (node a r N) s (threshold a r s N e) (debit (detector a r N) e) i *
        B.indicator (1 : ℝ → ℝ) (node a r N i)) -
          threshold a r s N e * B.indicator (1 : ℝ → ℝ) s := by
  letI := hμ.1
  letI := hν.1
  rw [← integral_indicator_one hb, ← integral_indicator_one hb]
  exact equality_pairing hN har hrs hc hμ hν hs ht _
    ((integrable_const _).indicator hb) ((integrable_const _).indicator hb)

theorem equality_disjoint (hN : 0 < N) (har : a < r) (hrs : r < s)
    (hc : ∀ k ≤ N, (detector a r N).coeff k ≠ 0)
    (hμ : Law μ a r) (hν : Law ν a 1) (hs : Shared μ ν N e)
    (ht : ν.real (Set.Icc s 1) = threshold a r s N e) :
    ∀ᵐ x ∂ν, (detector a r N).eval x ≠ 1 := by
  filter_upwards [(saturation hN har hrs hc hμ hν hs ht).2.2] with x hx
  split at hx
  · rw [hx]
    exact (detector_gt hN har hrs).ne'
  · rw [hx]
    norm_num

theorem sign_necessary (hN : 0 < N) (har : a < r) (hrs : r < s)
    (hc : ∀ k ≤ N, (detector a r N).coeff k ≠ 0)
    (hf : Feasible a r s N e (threshold a r s N e)) : SignOK a r s N e := by
  classical
  obtain ⟨μ,ν,hμ,hν,hs,ht⟩ := hf
  let v := node a r N
  let P := detector a r N
  let w := weight v s (threshold a r s N e) (debit P e)
  have hu := (saturation hN har hrs hc hμ hν hs ht).2.1
  have hv := equality_disjoint hN har hrs hc hμ hν hs ht
  intro i
  have hout : s ∉ ({v i} : Set ℝ) := ne_of_gt ((node_mem har i).2.trans_lt hrs)
  have hw : μ.real {v i} - ν.real {v i} = w i := by
    rw [equality_sets hN har hrs hc hμ hν hs ht _ (measurableSet_singleton (v i)),
      Set.indicator_of_notMem hout, mul_zero, sub_zero, sum_eq_single i]
    · simp [w,v,P]
    · intro j _ hji
      have hn : v j ∉ ({v i} : Set ℝ) := (node_mono hN har).injective.ne hji
      rw [Set.indicator_of_notMem hn, mul_zero]
    · simp
  change 0 ≤ P.eval (v i) * w i
  have habs : |P.eval (v i)| = 1 := by
    unfold P v
    rw [detector_node hN har, abs_pow, abs_neg, abs_one, one_pow]
  by_cases h : P.eval (v i) = 1
  · have hz : ν {v i} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hv] with x hx
      intro hem
      have hxi : x = v i := hem
      subst x
      exact hx h
    rw [h, one_mul, ← hw, measureReal_def ν, hz, ENNReal.toReal_zero, sub_zero]
    exact measureReal_nonneg
  · have hn : P.eval (v i) < 0 := lt_of_not_ge (fun h' => h ((abs_of_nonneg h').symm.trans habs))
    have hz : μ {v i} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hu] with x hx
      intro hem
      have hxi : x = v i := hem
      subst x
      exact h hx
    rw [← hw, measureReal_def μ, hz, ENNReal.toReal_zero]
    exact mul_nonneg_of_nonpos_of_nonpos hn.le (sub_nonpos.mpr measureReal_nonneg)

theorem unique_extremizers (hN : 0 < N) (har : a < r) (hrs : r < s)
    (hc : ∀ k ≤ N, (detector a r N).coeff k ≠ 0)
    (hμ : Law μ a r) (hν : Law ν a 1) (hs : Shared μ ν N e)
    (ht : ν.real (Set.Icc s 1) = threshold a r s N e)
    {μ' ν' : Measure ℝ} (hμ' : Law μ' a r) (hν' : Law ν' a 1) (hs' : Shared μ' ν' N e)
    (ht' : ν'.real (Set.Icc s 1) = threshold a r s N e) :
    μ = μ' ∧ ν = ν' := by
  letI := hμ.1
  letI := hν.1
  letI := hμ'.1
  letI := hν'.1
  let A := {x : ℝ | (detector a r N).eval x = 1}
  have hA : MeasurableSet A :=
    (isClosed_eq (detector a r N).continuous continuous_const).measurableSet
  have he (B : Set ℝ) (hB : MeasurableSet B) :
      μ.real B - ν.real B = μ'.real B - ν'.real B :=
    (equality_sets hN har hrs hc hμ hν hs ht B hB).trans
      (equality_sets hN har hrs hc hμ' hν' hs' ht' B hB).symm
  have hm (B : Set ℝ) (hB : MeasurableSet B) : μ.real B = μ'.real B := by
    have pos {ξ : Measure ℝ} (hx : ∀ᵐ x ∂ξ, x ∈ A) :
        ξ.real (B ∩ A) = ξ.real B := by
      rw [measureReal_def, measureReal_def]
      apply congrArg
      apply measure_congr
      filter_upwards [hx] with x hh
      exact propext (and_iff_left hh)
    have neg {ξ : Measure ℝ} (hx : ∀ᵐ x ∂ξ, x ∉ A) :
        ξ.real (B ∩ A) = 0 := by
      have hz : ξ (B ∩ A) = 0 :=
        measure_eq_zero_iff_ae_notMem.mpr (hx.mono fun _ hh hmem => hh hmem.2)
      rw [measureReal_def, hz, ENNReal.toReal_zero]
    have eq := he (B ∩ A) (hB.inter hA)
    rw [pos (ξ := μ) (saturation hN har hrs hc hμ hν hs ht).2.1,
      neg (ξ := ν) (equality_disjoint hN har hrs hc hμ hν hs ht),
      pos (ξ := μ') (saturation hN har hrs hc hμ' hν' hs' ht').2.1,
      neg (ξ := ν') (equality_disjoint hN har hrs hc hμ' hν' hs' ht'), sub_zero, sub_zero] at eq
    exact eq
  constructor
  · apply Measure.ext
    intro B hB
    have hh := congrArg ENNReal.ofReal (hm B hB)
    rw [ofReal_measureReal, ofReal_measureReal] at hh
    exact hh
  · apply Measure.ext
    intro B hB
    have eq : ν.real B = ν'.real B := by linarith [he B hB, hm B hB]
    have hh := congrArg ENNReal.ofReal eq
    rw [ofReal_measureReal, ofReal_measureReal] at hh
    exact hh

#print axioms equality_pairing
#print axioms equality_sets
#print axioms sign_necessary
#print axioms unique_extremizers
end Detection
