import Sharp

/-! Public statement written in raw measure language. This file will fail if the
proved sharp theorem acquires an extra premise, a different cutoff or a finite
input restriction. The affine transform below uses the expanded coordinates. -/
open MeasureTheory Polynomial
namespace Detection

theorem manuscript_two {a r s : ℝ} {N : ℕ} (hN : 0 < N)
    (har : a < r) (hrs : r < s) (hs : s ≤ 1) :
    IsGreatest
      {h : ℝ | ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        (∀ᵐ x ∂μ, x ∈ Set.Icc a r) ∧ (∀ᵐ x ∂ν, x ∈ Set.Icc a 1) ∧
        (∀ k : ℕ, k ≤ N → (∫ x, x^k ∂μ) = ∫ x, x^k ∂ν) ∧ ν.real (Set.Icc s 1) = h}
      (2 / (1 + (Chebyshev.T ℝ (N : ℤ)).eval ((2*s-a-r)/(r-a)))) := by
  have H := sharp_exact hN har hrs hs
  rw [detector_eval] at H
  constructor
  · obtain ⟨μ,ν,⟨p,u⟩,⟨q,v⟩,⟨y,hy⟩,ht⟩ := H.1
    refine ⟨μ,ν,p,q,u,v,fun k hk => ?_,ht⟩
    have h := hy k hk
    change moment μ k = moment ν k
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp h.1)).trans
      (sub_eq_zero.mp (abs_nonpos_iff.mp h.2)).symm
  · rintro h ⟨μ,ν,p,q,u,v,mom,ht⟩
    apply H.2
    refine ⟨μ,ν,⟨p,u⟩,⟨q,v⟩,⟨moment μ,fun k hk => ?_⟩,ht⟩
    simp [moment, mom k hk]

#print axioms manuscript_two
end Detection
