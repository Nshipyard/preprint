import Cubic
import Boundary

/-! Exact checks for the public example. Errors are fractions of the initial
total, applied separately to each reported moment, never to moment zero. -/
namespace Detection

theorem cubic_attainment_iff (e : ℝ) (he : 0 ≤ e) :
    IsGreatest {t | Feasible 0 (1/2) (3/4) 3 (err3 e) t} ((2+968*e)/27) ↔
      e ≤ 5/2872 := by
  have nonneg : ∀ k ≤ 3, 0 ≤ err3 e k := by
    intro k _
    unfold err3
    split <;> simp [he]
  rw [← (cubic_cost e).2.2,
    sharp_region (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by simp [err3]) nonneg,
    ← left_node_iff (by decide) (by norm_num) (by norm_num) (by norm_num) nonneg,
    cubic_signs]
  obtain ⟨a,b,c,d⟩ := cubic_system e
  constructor
  · intro h
    linarith only [a,b,c,d,h.1]
  · intro h
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem exact_maximum :
    IsGreatest {t | Feasible 0 (1/2) (3/4) 3 (err3 0) t} (2/27) := by
  simpa using (cubic_attainment_iff 0 le_rfl).mpr (by norm_num)

theorem one_in_thousand_maximum :
    IsGreatest {t | Feasible 0 (1/2) (3/4) 3 (err3 (1/1000)) t} (371/3375) := by
  have h := (cubic_attainment_iff (1/1000) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢
  exact h

theorem ten_percent_iff (e : ℝ) :
    Feasible 0 (1/2) (3/4) 3 (err3 e) (1/10) ↔ 7/9680 ≤ e := by
  constructor
  · intro h
    have hu := necessary (by decide) (by norm_num) (by norm_num) h
    rw [(cubic_cost e).2.2] at hu
    linarith
  · intro h
    have H := (cubic_attainment_iff (7/9680) (by norm_num)).mpr (by norm_num)
    have F : Feasible 0 (1/2) (3/4) 3 (err3 (7/9680)) (1/10) := by
      have f := H.1
      change Feasible _ _ _ _ _ _ at f
      norm_num at f ⊢
      exact f
    obtain ⟨μ,ν,hμ,hν,⟨y,hy⟩,ht⟩ := F
    refine ⟨μ,ν,hμ,hν,⟨y,?_⟩,ht⟩
    intro k hk
    have le : err3 (7/9680) k ≤ err3 e k := by
      unfold err3
      split <;> simp [h]
    exact ⟨(hy k hk).1.trans le, (hy k hk).2.trans le⟩

theorem public_claim :
    (∀ t, Feasible 0 (1/2) (3/4) 3 (err3 0) t → t < 1/10) ∧
    Feasible 0 (1/2) (3/4) 3 (err3 (1/1000)) (1/10) ∧
    (7.405 : ℝ) < 100 * (2/27) ∧ 100 * (2/27 : ℝ) < 7.415 ∧
    (10.985 : ℝ) < 100 * (371/3375) ∧ 100 * (371/3375 : ℝ) < 10.995 := by
  refine ⟨fun _ h => lt_of_le_of_lt (exact_maximum.2 h) (by norm_num),
    (ten_percent_iff _).mpr (by norm_num), ?_⟩
  norm_num

#print axioms cubic_attainment_iff
#print axioms exact_maximum
#print axioms one_in_thousand_maximum
#print axioms ten_percent_iff
#print axioms public_claim
end Detection
