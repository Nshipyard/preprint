import Links
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt
noncomputable section
namespace Wilson

variable {G J : Type*} [Group G] [Fintype J]

/-- The two entrywise equations used from a unitary representation. -/
structure Rep (G J : Type*) [Group G] [Fintype J] where
  ρ : G → J → J → ℂ
  mult : ∀ g h i j, ρ (g*h) i j = ∑ k, ρ g i k * ρ h k j
  inv : ∀ g i j, ρ g⁻¹ i j = star (ρ g j i)

def action (D : Rep G J) (b : ℝ) (g : G) := b * ∑ i, (D.ρ g i i).re

def coords (D : Rep G J) (b : ℝ) (p : J × J × Bool) (g : G) : ℝ :=
  Real.sqrt b * if p.2.2 then (D.ρ g p.1 p.2.1).re else (D.ρ g p.1 p.2.1).im

theorem gram_character (D : Rep G J) {b : ℝ} (hb : 0 ≤ b) (g h : G) :
    action D b (g*h⁻¹) = ∑ p, coords D b p g * coords D b p h := by
  unfold action
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.mult, Complex.re_sum, Finset.mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [D.inv]
  simp [coords, Complex.mul_re]
  linear_combination -((D.ρ g i j).re * (D.ρ h i j).re +
    (D.ρ g i j).im * (D.ρ h i j).im) * Real.sq_sqrt hb

end Wilson
end

namespace Wilson
variable {G J V E : Type*} [Group G] [Fintype J] [Fintype E]

theorem time_factor (src dst : E → V) (D : Rep G J) {b : ℝ} (hb : 0 ≤ b)
    (h : V → G) (u w : E → G) :
    Real.exp (gram (feature (coords D b)) (u, gauge src dst h w)) =
    ∏ e, Real.exp (action D b (u e * h (dst e) * (w e)⁻¹ * (h (src e))⁻¹)) :=
  temporal src dst (coords D b) (action D b) (gram_character D hb) h u w

theorem coords_cont [TopologicalSpace G] (D : Rep G J)
    (hc : ∀ i j, Continuous (fun g => D.ρ g i j)) (b : ℝ) (p : J × J × Bool) :
    Continuous (coords D b p) := by
  rcases p with ⟨i,j,t⟩
  cases t
  · exact continuous_const.mul (Complex.continuous_im.comp (hc i j))
  · exact continuous_const.mul (Complex.continuous_re.comp (hc i j))

end Wilson
