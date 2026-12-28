import Gauge
open MeasureTheory
noncomputable section
namespace Wilson

variable {V E I G : Type*} [Fintype E] [Fintype I] [Group G]
  (src dst : E → V) (v : I → G → ℝ)

def feature (p : E × I) (u : E → G) := v p.2 (u p.1)

theorem temporal (χ : G → ℝ)
    (rep : ∀ g k, χ (g*k⁻¹) = ∑ i, v i g * v i k)
    (h : V → G) (u w : E → G) :
    Real.exp (gram (feature v) (u, gauge src dst h w)) =
    ∏ e, Real.exp (χ (u e * h (dst e) * (w e)⁻¹ * (h (src e))⁻¹)) := by
  simp_rw [← plaquette src dst h u w, rep]
  unfold gram paired feature
  rw [Fintype.sum_prod_type, Real.exp_sum]

omit [Fintype E] in
theorem cancel (h : V → G) (u : E → G) :
    gauge src dst h⁻¹ (gauge src dst h u) = u := by
  rw [gauge_mul, inv_mul_cancel]
  funext e
  simp [gauge]

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [Fintype E] [Fintype I] in
theorem continuous_gauge : Continuous (Function.uncurry (gauge (G := G) src dst)) := by
  apply continuous_pi
  intro e
  exact (((continuous_apply (src e)).comp continuous_fst).mul
    ((continuous_apply e).comp continuous_snd)).mul
    ((continuous_apply (dst e)).comp continuous_fst).inv

end Wilson
end
