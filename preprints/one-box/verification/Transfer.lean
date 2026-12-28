import Haar
import Character

open MeasureTheory Measure
noncomputable section
namespace Wilson

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [Fintype I] (μ : Measure X) [IsFiniteMeasure μ]

theorem symmetricK {v : I → X → ℝ} (hv : ∀ i, Continuous (v i))
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    pair μ f (K μ v g) = pair μ g (K μ v f) := by
  have cont : Continuous (Function.uncurry (fun x y => f x * (kernel v x y * g y))) :=
    (hf.comp continuous_fst).mul ((gc hv).rexp.mul (hg.comp continuous_snd))
  unfold pair K
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (integ cont)]
  have sym (x y : X) : kernel v y x = kernel v x y := by
    unfold kernel gram paired
    simp only [mul_comm]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only
  rw [sym y x]
  ring

variable [T2Space X] {H : Type*} [TopologicalSpace H] [MeasurableSpace H]
  [BorelSpace H] [CompactSpace H] (ν : Measure H) [IsProbabilityMeasure ν] (act : H → X → X)

theorem form {v : I → X → ℝ} (hv : ∀ i, Continuous (v i))
    (ha : Continuous (Function.uncurry act)) {d f g : X → ℝ}
    (hd : Continuous d) (hf : Continuous f) (hg : Continuous g)
    (adj : ∀ a b : X → ℝ, Continuous a → Continuous b →
      pair μ a (project ν act b) = pair μ (project ν act a) b) :
    pair μ f (transfer μ ν act v d g) =
    pair μ (dress ν act d f) (K μ v (dress ν act d g)) := by
  have hc := contP ν act ha (hd.mul hg)
  change _ = pair μ (project ν act (d*f)) (K μ v (project ν act (d*g)))
  rw [← adj _ _ (hd.mul hf) (Kcontinuous μ hv hc)]
  unfold pair
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change f x * (d x * project ν act (K μ v (project ν act (d*g))) x) =
    d x * f x * project ν act (K μ v (project ν act (d*g))) x
  ring
end Wilson
end

namespace Wilson
open MeasureTheory Measure
variable {V E G J : Type*} [Fintype E] [Fintype V] [Fintype J] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (src dst : E → V)
  (μ : Measure (E → G)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  (ν : Measure (V → G)) [IsProbabilityMeasure ν] [ν.IsInvInvariant]

theorem wilson_form (D : Rep G J) (hc : ∀ i j, Continuous (fun g => D.ρ g i j))
    (b : ℝ) {d f g : (E → G) → ℝ} (hd : Continuous d) (hf : Continuous f) (hg : Continuous g) :
    let T := transfer μ ν (gauge src dst) (feature (coords D b)) d
    Continuous (T f) ∧ 0 ≤ pair μ f (T f) ∧ pair μ f (T g) = pair μ g (T f) := by
  have hv : ∀ p, Continuous (feature (E := E) (coords D b) p) :=
    fun p => (coords_cont D hc b p.2).comp (continuous_apply p.1)
  have ha := continuous_gauge (G := G) src dst
  have adj := project_adjoint μ ν _ ha (cancel src dst) (preserve src dst μ)
  refine ⟨transfer_cont μ ν _ hv ha hd hf, gauge_positive src dst μ ν (coords_cont D hc b) hd hf, ?_⟩
  rw [form μ ν _ hv ha hd hf hg adj, form μ ν _ hv ha hd hg hf adj]
  exact symmetricK μ hv (contP ν _ ha (hd.mul hf)) (contP ν _ ha (hd.mul hg))

end Wilson

namespace Wilson
open MeasureTheory Measure
variable {V E G I : Type*} [Group G] [Fintype I] [MeasurableSpace G] [MeasurableMul G]
  (src dst : E → V) (μ : Measure (E → G))
  (ν : Measure (V → G)) [ν.IsMulRightInvariant]

theorem output_invariant (v : I → (E → G) → ℝ) (d f : (E → G) → ℝ)
    (hd : ∀ h x, d (gauge src dst h x) = d x) (k : V → G) (x : E → G) :
    transfer μ ν (gauge src dst) v d f (gauge src dst k x) =
    transfer μ ν (gauge src dst) v d f x := by
  unfold transfer
  rw [hd, invariant ν _ (gauge_mul src dst)]

end Wilson

/-- Closing a finite time cycle joins the two spatial half weights.
This equality is pointwise, prior to integration. -/
theorem Wilson.close_cycle {T : Type*} [Fintype T] (next : Equiv.Perm T) (d k : T → ℝ) :
    (∏ i, d i * k i * d (next i)) = ∏ i, d i ^ 2 * k i := by
  simp only [Finset.prod_mul_distrib, Finset.prod_pow, Equiv.prod_comp next d]
  ring
