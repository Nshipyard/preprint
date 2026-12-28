import WBase
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Wilson
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
  {I : Type*} [Fintype I]

def paired (f : X → ℝ) (p : X × X) := f p.1 * f p.2
def gram (v : I → X → ℝ) (p : X × X) := ∑ i, paired (v i) p

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem pc {f : X → ℝ} (hf : Continuous f) : Continuous (paired f) :=
  (hf.comp continuous_fst).mul (hf.comp continuous_snd)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem gc {v : I → X → ℝ} (hv : ∀ i, Continuous (v i)) : Continuous (gram v) :=
  continuous_finsetSum _ fun i _ => pc (hv i)

theorem integ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → ℝ}
    (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem tensor {v : I → X → ℝ} (hv : ∀ i, Continuous (v i)) (n : ℕ)
    (f : X → ℝ) (hf : Continuous f) :
    0 ≤ ∫ p, paired f p * gram v p ^ n ∂(μ.prod μ) := by
  induction n generalizing f with
  | zero =>
    simp only [pow_zero, mul_one, paired, integral_prod_mul]
    exact mul_self_nonneg _
  | succ n ih =>
    have eq : (fun p => paired f p * gram v p ^ (n+1)) =
        fun p => ∑ i, paired (fun x => f x * v i x) p * gram v p ^ n := by
      funext p
      rw [pow_succ]
      change paired f p * (gram v p ^ n * ∑ i, paired (v i) p) = _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold paired
      ring
    rw [eq, integral_finsetSum]
    · exact Finset.sum_nonneg fun i _ => ih _ (hf.mul (hv i))
    · exact fun i _ => integ ((pc (hf.mul (hv i))).mul ((gc hv).pow n))

def partialExp (n : ℕ) (z : ℝ) := ∑ k ∈ Finset.range n, z ^ k / (k.factorial : ℝ)

theorem series (z : ℝ) : HasSum (fun k : ℕ => z^k / (k.factorial : ℝ)) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

theorem dominate (n : ℕ) (z : ℝ) : |partialExp n z| ≤ Real.exp |z| := by
  unfold partialExp
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [abs_div, abs_pow, Nat.abs_cast]
  rw [← (series |z|).tsum_eq]
  exact (series |z|).summable.sum_le_tsum (Finset.range n) (fun k _ => by positivity)

theorem positive {v : I → X → ℝ} (hv : ∀ i, Continuous (v i))
    (f : X → ℝ) (hf : Continuous f) :
    0 ≤ ∫ p, paired f p * Real.exp (gram v p) ∂(μ.prod μ) := by
  let A := fun n (p : X × X) => paired f p * partialExp n (gram v p)
  have cont (n : ℕ) : Continuous (A n) :=
    (pc hf).mul (continuous_finsetSum _ fun k _ => ((gc hv).pow k).div_const _)
  have lim : Tendsto (fun n => ∫ p, A n p ∂(μ.prod μ)) atTop
      (𝓝 (∫ p, paired f p * Real.exp (gram v p) ∂(μ.prod μ))) := by
    apply tendsto_integral_of_dominated_convergence
      (fun p => |paired f p| * Real.exp |gram v p|)
      (fun n => (cont n).aestronglyMeasurable)
      (integ ((pc hf).abs.mul ((gc hv).abs.rexp)))
    · intro n
      apply ae_of_all
      intro p
      unfold A
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (dominate n _) (abs_nonneg _)
    · exact ae_of_all _ fun p => (series (gram v p)).tendsto_sum_nat.const_mul (paired f p)
  apply ge_of_tendsto lim
  apply Eventually.of_forall
  intro n
  unfold A partialExp
  simp_rw [Finset.mul_sum, ← mul_div_assoc, div_eq_mul_inv]
  rw [integral_finsetSum]
  · apply Finset.sum_nonneg
    intro k _
    rw [integral_mul_const]
    exact mul_nonneg (tensor μ hv k f hf) (by positivity)
  · exact fun k _ => integ (((pc hf).mul ((gc hv).pow k)).mul continuous_const)

end Wilson
end
