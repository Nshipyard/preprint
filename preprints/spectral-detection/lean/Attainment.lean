import Bodies
import Boundary
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Attainment of the true optimum, even outside the sharp region. -/
noncomputable section
open MeasureTheory Set
namespace Detection
variable {a b r s : ℝ} {N : ℕ} {e : ℕ → ℝ}

private abbrev P (a b : ℝ) := ProbabilityMeasure (Icc a b)
private def liftLaw (p : P a b) : Measure ℝ :=
  (p : Measure (Icc a b)).map Subtype.val

private theorem supported (p : P a b) : Law (liftLaw p) a b := by
  refine ⟨Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable, ?_⟩
  exact (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).mpr
    (Filter.Eventually.of_forall fun x => x.property)

private theorem represent {μ : Measure ℝ} (h : Law μ a b) :
    ∃ p : P a b, liftLaw p = μ := by
  let m := μ.comap (Subtype.val : Icc a b → ℝ)
  have eq : m.map Subtype.val = μ :=
    (map_comap_subtype_coe measurableSet_Icc μ).trans (Measure.restrict_eq_self_of_ae_mem h.2)
  haveI : IsProbabilityMeasure (m.map Subtype.val) := eq.symm ▸ h.1
  exact ⟨⟨m, Measure.isProbabilityMeasure_of_map Subtype.val⟩, eq⟩

private theorem cont (k : ℕ) : Continuous (fun p : P a b => moment (liftLaw p) k) := by
  have h := ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun x => (x : ℝ)^k, by fun_prop⟩ : C(Icc a b, ℝ))
  apply h.congr
  intro p
  exact (integral_map measurable_subtype_coe.aemeasurable
    (f := fun x : ℝ => x^k) (by fun_prop)).symm

theorem maximum_exists (har : a ≤ r) (ha : a ≤ 1) (s : ℝ) (he : ∀ k ≤ N, 0 ≤ e k) :
    ∃ t, IsGreatest {t | Feasible a r s N e t} t := by
  let K := {p : P a r × P a 1 | Shared (liftLaw p.1) (liftLaw p.2) N e}
  have kc : IsCompact K := by
    have eq : K = ⋂ k : ℕ, ⋂ _ : k ≤ N, {p : P a r × P a 1 |
        |moment (liftLaw p.1) k - moment (liftLaw p.2) k| ≤ 2 * e k} := by
      ext p
      simp only [K, mem_setOf_eq, mem_iInter, Shared]
      constructor
      · rintro ⟨y, hy⟩ k hk
        obtain ⟨h₁,h₂⟩ := hy k hk
        exact (abs_sub_le _ (y k) _).trans (by rw [abs_sub_comm (y k), two_mul]; exact add_le_add h₁ h₂)
      · exact fun h => ⟨fun k => (moment (liftLaw p.1) k + moment (liftLaw p.2) k)/2,
          fun k hk => midpoint _ _ _ (h k hk)⟩
    rw [eq]
    exact (isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le (((cont k).comp continuous_fst).sub ((cont k).comp continuous_snd)).abs
        continuous_const).isCompact
  have kn : K.Nonempty := by
    obtain ⟨p,hp⟩ := represent (μ := Measure.dirac a) (a := a) (b := r)
      ⟨inferInstance, by simp [har]⟩
    obtain ⟨q,hq⟩ := represent (μ := Measure.dirac a) (a := a) (b := 1)
      ⟨inferInstance, by simp [ha]⟩
    refine ⟨(p,q), ?_⟩
    change Shared (liftLaw p) (liftLaw q) N e
    rw [hp,hq]
    exact ⟨moment (Measure.dirac a), fun k hk => by simp [he k hk]⟩
  let f := fun p : P a r × P a 1 => liftLaw p.2 (Icc s 1)
  have usc : UpperSemicontinuous f := by
    apply upperSemicontinuous_iff_limsup_le.mpr
    intro p
    simp only [f, liftLaw, Measure.map_apply measurable_subtype_coe measurableSet_Icc]
    exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (continuous_snd.tendsto p) (isClosed_Icc.preimage continuous_subtype_val)
  obtain ⟨p,hp,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn kn kc (usc.upperSemicontinuousOn K)
  refine ⟨(f p).toReal, ⟨liftLaw p.1, liftLaw p.2, supported _, supported _, hp, rfl⟩, ?_⟩
  rintro _ ⟨μ,ν,hμ,hν,hshared,rfl⟩
  obtain ⟨u,rfl⟩ := represent hμ
  obtain ⟨v,rfl⟩ := represent hν
  haveI := (supported p.2).1
  exact ENNReal.toReal_mono (measure_ne_top (liftLaw p.2) _) (show f (u,v) ≤ f p from hm hshared)

theorem strict_supremum (hN : 0 < N) (ha : 0 ≤ a) (har : a < r)
    (hrs : r < s) (hs : s ≤ 1) (he : ∀ k ≤ N, 0 ≤ e k)
    (bad : 1 < ∑ k ∈ Finset.range (N+1), e k * leftPrice a r s N k) :
    sSup {t | Feasible a r s N e t} < threshold a r s N e := by
  obtain ⟨t, ht⟩ := maximum_exists har.le (har.le.trans (hrs.le.trans hs)) s he
  rw [ht.csSup_eq]
  exact outside_region hN ha har hrs he bad ht.1

#print axioms maximum_exists
#print axioms strict_supremum
end Detection
