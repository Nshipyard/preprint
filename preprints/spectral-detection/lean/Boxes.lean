import Bodies
/-! Arbitrary deterministic error boxes. Coefficient vectors index monomials 0 through N. -/
open MeasureTheory Set
open scoped Pointwise
noncomputable section
namespace Detection
variable {N : ℕ} {a r s η : ℝ} {e : Vec N}
def pairing (c y : Vec N) := ∑ i, c i * y i
def testPoly (c : Vec N) (x : ℝ) := pairing c (curve N x)
def price (c e : Vec N) := ∑ i, e i * |c i|

/-- A classifier accepts exactly the promised alternative on admissible reports. -/
def DecidableBox (a r s η : ℝ) (e : Vec N) : Prop :=
  ∃ accept : Vec N → Prop,
    (∀ μ, Law μ a r → ∀ d ∈ Icc (-e) e, ¬ accept (vec N μ + d)) ∧
    (∀ ν, Law ν a 1 → η ≤ ν.real (Icc s 1) → ∀ d ∈ Icc (-e) e, accept (vec N ν + d))

/-- Existential form of J > 0, with attained extrema. -/
def PositiveJ (a r s η : ℝ) (e : Vec N) : Prop :=
  ∃ (c : Vec N) (x y z : ℝ), x ∈ Icc a r ∧ y ∈ Icc s 1 ∧ z ∈ Icc a 1 ∧
    IsMaxOn (testPoly c) (Icc a r) x ∧ IsMinOn (testPoly c) (Icc s 1) y ∧
    IsMinOn (testPoly c) (Icc a 1) z ∧
    0 < η * testPoly c y + (1-η) * testPoly c z - testPoly c x - 2*price c e

theorem closed_test (har : a ≤ r) (hrs : r ≤ s) (hs : s ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (he : ∀ i, 0 ≤ e i)
    (h : DecidableBox a r s η e) : PositiveJ a r s η e := by
  let B := Icc (-e) e
  let null := body N a r + B
  let alt := (η • body N s 1 + (1-η) • body N a 1) + B
  have dis : Disjoint null alt := by
    obtain ⟨accept,h0,h1⟩ := h
    apply Set.disjoint_left.mpr
    intro q hq hq'
    obtain ⟨w,hw,d,hd,eq⟩ := Set.mem_add.mp hq
    obtain ⟨μ,hμ,rfl⟩ := body_law hw
    have bad : ¬ accept q := eq ▸ h0 μ hμ d hd
    obtain ⟨l,hl,d',hd',eq'⟩ := Set.mem_add.mp hq'
    obtain ⟨i,hi,j,hj,rfl⟩ := Set.mem_add.mp hl
    obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp hi
    obtain ⟨z,hz,rfl⟩ := Set.mem_smul_set.mp hj
    obtain ⟨ν,hν,rfl⟩ := body_law hy
    obtain ⟨ρ,hρ,rfl⟩ := body_law hz
    have hs' := har.trans hrs
    have hν' : Law ν a 1 := ⟨hν.1,hν.2.mono fun _ hx => ⟨hs'.trans hx.1,hx.2⟩⟩
    have hv := sub_nonneg.mpr hη'
    obtain ⟨hlaw,htail⟩ := tail_mix hν hρ hs' hη hv (by ring)
    apply bad
    rw [← eq', ← vec_mix N hν' hρ hη hv]
    exact h1 _ hlaw htail d' hd'
  have cb : Convex ℝ B := convex_Icc _ _
  have kb : IsCompact B := isCompact_Icc
  obtain ⟨L,u,v,h0,hu,h1⟩ := geometric_hahn_banach_compact_closed
    ((convex_body N a r).add cb) ((compact_body N a r).add kb)
    ((((convex_body N s 1).smul η).add ((convex_body N a 1).smul (1-η))).add cb)
    ((((compact_body N s 1).smul η).add ((compact_body N a 1).smul (1-η))).add kb).isClosed dis
  let c : Vec N := fun i => L (Pi.single i 1)
  have lin (z : Vec N) : L z = pairing c z := by
    conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change L (Pi.single i (z i)) = L (Pi.single i 1) * z i
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul]
    simp
  let d : Vec N := fun i => if 0 ≤ c i then e i else -e i
  have hd : d ∈ B := by
    constructor <;> intro i <;> simp only [d, Pi.neg_apply] <;> split <;> linarith [he i]
  have hn : -d ∈ B := ⟨neg_le_neg hd.2, neg_le.mp (by simpa using hd.1)⟩
  have cost : L d = price c e := by
    rw [lin]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [d]
    split
    · rename_i hc
      rw [abs_of_nonneg hc, mul_comm]
    · rename_i hc
      rw [abs_of_neg (lt_of_not_ge hc)]
      ring
  have hc : Continuous (testPoly c) := by unfold testPoly pairing curve; fun_prop
  obtain ⟨x,hx,mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr har) hc.continuousOn
  obtain ⟨y,hy,my⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs) hc.continuousOn
  obtain ⟨z,hz,mz⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr ((har.trans hrs).trans hs)) hc.continuousOn
  refine ⟨c,x,y,z,hx,hy,hz,mx,my,mz,?_⟩
  have hx' := h0 _ (Set.add_mem_add (curve_mem N hx) hd)
  have hy' := h1 _ (Set.add_mem_add (Set.add_mem_add
    (Set.smul_mem_smul_set (curve_mem N hy)) (Set.smul_mem_smul_set (curve_mem N hz))) hn)
  rw [map_add, cost, lin] at hx'
  rw [map_add, map_neg, cost, map_add, map_smul, map_smul, lin, lin,
    smul_eq_mul, smul_eq_mul] at hy'
  unfold testPoly
  linarith

theorem poly_mean (c : Vec N) {μ : Measure ℝ} {b : ℝ} (hμ : Law μ a b) :
    ∫ x, testPoly c x ∂μ = pairing c (vec N μ) := by
  have hi (k : Fin (N+1)) : Integrable (fun x : ℝ => c k * x^k.val) μ :=
    law_integral hμ (by fun_prop)
  unfold testPoly pairing curve vec moment
  rw [integral_finsetSum _ (fun k _ => hi k)]
  simp only [integral_const_mul]

theorem box_decision (hrs : r ≤ s) (h : PositiveJ a r s η e) :
    DecidableBox a r s η e := by
  obtain ⟨c,x,y,z,hx,hy,_,mx,my,mz,hgap⟩ := h
  have hc : Continuous (testPoly c) := by unfold testPoly pairing curve; fun_prop
  have err (w d : Vec N) (hd : d ∈ Icc (-e) e) :
      |pairing c (w+d) - pairing c w| ≤ price c e := by
    unfold pairing price
    rw [← Finset.sum_sub_distrib]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro i _
    rw [Pi.add_apply, mul_add, add_sub_cancel_left, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hd.1 i,hd.2 i⟩) (abs_nonneg _)
  refine ⟨fun q => testPoly c x + price c e < pairing c q,?_,?_⟩
  · intro μ hμ d hd
    letI := hμ.1
    have hu : (∫ t, testPoly c t ∂μ) ≤ ∫ _ : ℝ, testPoly c x ∂μ :=
      integral_mono_ae (law_integral hμ hc) (integrable_const _) (hμ.2.mono fun _ ht => mx ht)
    rw [poly_mean c hμ, integral_const,probReal_univ,one_smul] at hu
    exact not_lt.mpr (by linarith [(abs_le.mp (err (vec N μ) d hd)).2])
  · intro ν hν htail d hd
    letI := hν.1
    let w := testPoly c y - testPoly c z
    have hw : 0 ≤ w := sub_nonneg.mpr (mz (show y ∈ Icc a 1 from
      ⟨(hx.1.trans hx.2).trans (hrs.trans hy.1),hy.2⟩))
    have hi := (integrable_const (μ := ν) w).indicator (measurableSet_Icc (a := s) (b := (1:ℝ)))
    have hl : (∫ t, testPoly c z + (Icc s 1).indicator (fun _ => w) t ∂ν) ≤
        ∫ t, testPoly c t ∂ν := by
      apply integral_mono_ae ((integrable_const _).add hi) (law_integral hν hc)
      filter_upwards [hν.2] with t ht
      rw [Pi.add_apply]
      by_cases h : t ∈ Icc s 1
      · rw [indicator_of_mem h]
        dsimp [w]
        linarith [show testPoly c y ≤ testPoly c t from my h]
      · rw [indicator_of_notMem h, add_zero]
        exact mz ht
    rw [poly_mean c hν, integral_add (integrable_const _) hi, integral_const,
      probReal_univ,one_smul,integral_indicator_const _ measurableSet_Icc,smul_eq_mul] at hl
    have hmul := mul_le_mul_of_nonneg_right htail hw
    unfold w at hl hmul
    linarith [(abs_le.mp (err (vec N ν) d hd)).1]

theorem proposition_four (har : a ≤ r) (hrs : r ≤ s) (hs : s ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (he : ∀ i, 0 ≤ e i) :
    DecidableBox a r s η e ↔ PositiveJ a r s η e :=
  ⟨closed_test har hrs hs hη hη' he, box_decision hrs⟩

#print axioms proposition_four
end Detection
