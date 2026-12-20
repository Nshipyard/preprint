import Score
noncomputable section
namespace Slice
open MeasureTheory Finset
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable {I : Type} [Fintype I] {r : I → Flow Ω} {V f : Obs Ω} {B : I → Obs Ω}
variable (μ : Measure Ω) [IsFiniteMeasure μ]
variable {K : Type} [Fintype K]
/-- Apply the same integrated identity simultaneously to a family of readings,
with varying active sets represented by padding missing directions by the identity flow. -/
theorem joint {F : K → Obs Ω} {R : K → I → Flow Ω} {P : K → I → Obs Ω}
    (J : ∀ k, Jet (R k) V (P k) (F k))
    (inv : ∀ k i, Invariant μ (R k i)) (v : ∀ k i, Along (R k i) V (P k i)) :
    (∑ k, avg μ V (J k).energy)^2 ≤
      (∑ k, avg μ V (F k * F k)) * (∑ k, avg μ V ((J k).Y * (J k).Y)) := by
  let L := avg μ V
  let A := ∑ k, L (F k * F k)
  let D := ∑ k, L ((J k).Y * (J k).Y)
  let G := ∑ k, L (J k).energy
  have nn (a : Obs Ω) : 0 ≤ L (a*a) := by
    rw [← L.map_zero]
    exact monotoneAvg μ V (fun x => mul_self_nonneg (a x))
  have ha : 0 ≤ A := sum_nonneg fun k _ => nn (F k)
  have hd : 0 ≤ D := sum_nonneg fun k _ => nn (J k).Y
  have h (t : ℝ) : 0 ≤ t^2*A-2*t*G+D := by
    unfold A D G
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_nonneg
    intro k _
    have z := nn (t • F k - (J k).Y)
    rw [show (t • F k - (J k).Y)*(t • F k - (J k).Y) =
         t^2 • (F k * F k) - (2*t) • (F k * (J k).Y) + (J k).Y * (J k).Y by
         ext x; simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
           ContinuousMap.mul_apply, ContinuousMap.sub_apply]; ring,
        map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at z
    have id : L (F k * (J k).Y) = L (J k).energy :=
      (J k).test μ (inv k) (v k) _ _ (J k).first
    rwa [id] at z
  change G^2 ≤ A*D
  rcases ha.eq_or_lt with z|z
  · rw [← z,zero_mul]
    by_contra! hp
    have hn : G ≠ 0 := by intro eq; rw [eq] at hp; norm_num at hp
    have d := h ((D+1)/G)
    rw [← z,mul_zero, mul_assoc 2,div_mul_cancel₀ _ hn] at d
    linarith
  · have d := h (G/A)
    field_simp at d
    nlinarith

theorem inner {F : K → Obs Ω} {R : K → I → Flow Ω} {P : K → I → Obs Ω}
    (J : ∀ k, Jet (R k) V (P k) (F k)) (b M : ℝ)
    (inv : ∀ k i, Invariant μ (R k i)) (v : ∀ k i, Along (R k i) V (P k i))
    (energy : 8*M ≤ ∑ k, avg μ V (J k).energy)
    (diag : (∑ k, (avg μ V (J k).diagonal + avg μ V (J k).mixedSq)) ≤ 12*M)
    (curv : (∑ k, avg μ V (J k).curvature) ≤ 6*b*∑ k, avg μ V (J k).energy)
    (hb : 0 ≤ b) :
    8*M ≤ (7/2+6*b)*(∑ k, avg μ V (F k * F k)) := by
  have h := joint μ J inv v
  have eq (k : K) := (J k).identity μ (inv k) (v k)
  simp only [eq, sum_add_distrib,← mul_sum] at h
  rw [sum_add_distrib] at diag
  let G := ∑ k, avg μ V (J k).energy
  let X := ∑ k, avg μ V (F k*F k)
  have hx : 0 ≤ X := by
    apply sum_nonneg
    intro i _
    rw [← (avg μ V).map_zero]
    exact monotoneAvg μ V (fun x => mul_self_nonneg (F i x))
  by_cases m : M ≤ 0
  · exact le_trans (by linarith : 8*M ≤ 0) (mul_nonneg (by positivity) hx)
  have hg : 0 < G := by unfold G; linarith
  apply energy.trans
  apply le_of_mul_le_mul_right _ hg
  rw [← pow_two]
  apply h.trans
  rw [mul_comm (7/2+6*b), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hx
  unfold G
  linarith

theorem sharpen (d M b G : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (low : 8*M ≤ (7/2+6*b)*G)
    (h : G^2 ≤ d*(84*M+(19*b-1)*G)) :
    8*M ≤ (7/2+6*b)*(143/4+82*b)*d := by
  by_cases g : G ≤ 0
  · exact low.trans ((mul_nonpos_of_nonneg_of_nonpos (by positivity) g).trans (by positivity))
  have hp := lt_of_not_ge g
  have u : 84*M+(19*b-1)*G ≤ (143/4+82*b)*G := by linarith
  have z : G ≤ (143/4+82*b)*d := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith [mul_le_mul_of_nonneg_left u hd]
  rw [mul_assoc]
  exact low.trans (mul_le_mul_of_nonneg_left z (by positivity))

theorem compare (d M b : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : 8*M ≤ (7/2+6*b)*(143/4+82*b)*d) :
    8*M/((4+6*b)*(44+83*b)) ≤ d := by
  rw [div_le_iff₀ (by positivity),mul_comm d]
  apply h.trans
  exact mul_le_mul_of_nonneg_right (by nlinarith) hd
end Slice
