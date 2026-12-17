import LeftNode
import Equality

/-! Exact validity region for the noisy Chebyshev value. -/
open MeasureTheory Finset
namespace Detection
variable {a r s : ℝ} {N : ℕ} {e : ℕ → ℝ}

/-- In the compact transfer interval model, one endpoint inequality
characterizes attainment over *all* pairs of probability laws. -/
theorem sharp_region (hN : 0 < N) (ha : 0 ≤ a) (har : a < r)
    (hrs : r < s) (hs : s ≤ 1) (ez : e 0 = 0) (he : ∀ k ≤ N, 0 ≤ e k) :
    IsGreatest {t | Feasible a r s N e t} (threshold a r s N e) ↔
      ∑ k ∈ range (N+1), e k * leftPrice a r s N k ≤ 1 := by
  refine ⟨fun h => (left_node_iff hN ha har hrs he).mp
    (sign_necessary hN har hrs ?_ h.1), sharp_left_node hN ha har hrs hs ez he⟩
  exact fun _ hk => detector_coeff_ne_zero hN ha har hk

theorem outside_region (hN : 0 < N) (ha : 0 ≤ a) (har : a < r)
    (hrs : r < s) (he : ∀ k ≤ N, 0 ≤ e k)
    (bad : 1 < ∑ k ∈ range (N+1), e k * leftPrice a r s N k)
    {t : ℝ} (h : Feasible a r s N e t) : t < threshold a r s N e := by
  refine lt_of_le_of_ne (necessary hN har hrs h) ?_
  intro heq
  subst t
  exact (not_le.mpr bad) ((left_node_iff hN ha har hrs he).mp
    (sign_necessary hN har hrs (fun _ hk => detector_coeff_ne_zero hN ha har hk) h))

theorem unique_pair (hN : 0 < N) (ha : 0 ≤ a) (har : a < r) (hrs : r < s)
    {μ ν μ' ν' : Measure ℝ}
    (hμ : Law μ a r) (hν : Law ν a 1) (hm : Shared μ ν N e)
    (ht : ν.real (Set.Icc s 1) = threshold a r s N e)
    (hμ' : Law μ' a r) (hν' : Law ν' a 1) (hm' : Shared μ' ν' N e)
    (ht' : ν'.real (Set.Icc s 1) = threshold a r s N e) :
    μ = μ' ∧ ν = ν' :=
  unique_extremizers hN har hrs (fun _ hk => detector_coeff_ne_zero hN ha har hk)
    hμ hν hm ht hμ' hν' hm' ht'

#print axioms sharp_region
#print axioms outside_region
#print axioms unique_pair
end Detection
