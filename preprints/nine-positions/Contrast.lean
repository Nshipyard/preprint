import Ordinary
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp

open MeasureTheory Matrix Finset
namespace Ordinary

/-- The row norm estimate is derived from the left inverse, without choosing a
measurable kernel vector. B can be the maximum absolute row sum of S. -/
theorem inverseBound (R S : Matrix N N ℝ) (B : ℝ) (hB : 0 < B)
    (h : S * R = 1) (rows : ∀ i, ∑ j, |S i j| ≤ B)
    (v : N → ℝ) (i : N) : ∃ k, (1/B) * |v i| ≤ |(R *ᵥ v) k| := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => |(R *ᵥ v) j|) univ_nonempty
  refine ⟨k, ?_⟩
  rw [one_div, inv_mul_le_iff₀ hB]
  have eq : S *ᵥ (R *ᵥ v) = v := by rw [mulVec_mulVec, h, one_mulVec]
  calc
    |v i| = |∑ j, S i j * (R *ᵥ v) j| := congrArg abs (congrFun eq i).symm
    _ ≤ ∑ j, |S i j * (R *ᵥ v) j| := abs_sum_le_sum_abs _ _
    _ ≤ (∑ j, |S i j|) * |(R *ᵥ v) k| := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hk j hj) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (rows i) (abs_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem contrast450 (A : Ω → Matrix N (Fin 8) ℝ) (R S : Matrix N N ℝ)
    (p : Ω → ℝ) (B δ : ℝ) (hB : 0 < B) (h : S * R = 1)
    (rows : ∀ i, ∑ j, |S i j| ≤ B) (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (ip : Integrable p μ) (mass : ∫ x, p x ∂μ = 1)
    (ie : ∀ i j, Integrable (fun x => |p x * R i j - (A x * (A x).transpose) i j|) μ)
    (budget : ∀ i j, (∫ x, |p x * R i j - (A x * (A x).transpose) i j| ∂μ) ≤
      if i = j then 2*δ else 6*δ) : 1 ≤ 450*δ*B := by
  let E := fun i j x => |p x * R i j - (A x * (A x).transpose) i j|
  have le : (∫ x, p x * (1/B) ∂μ) ≤ ∫ x, ∑ i, ∑ j, E i j x ∂μ := by
    apply integral_mono_ae (ip.mul_const _) (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => ie i j)
    filter_upwards [hp] with x hx
    exact inverseCost (A x) R _ _ hx (fun v i _ => inverseBound R S B hB h rows v i)
  rw [integral_mul_const, mass, one_mul, integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ fun j _ => ie i j)] at le
  apply (div_le_iff₀ hB).mp
  apply le.trans
  have row (i : N) : (∫ x, ∑ j, E i j x ∂μ) ≤ 50*δ := by
    rw [integral_finsetSum _ (fun j _ => ie i j)]
    apply (sum_le_sum fun j _ => budget i j).trans
    simp only [show ∀ j : N, (if i = j then 2*δ else 6*δ) =
      6*δ - (if i = j then 4*δ else 0) from fun j => by split <;> ring]
    rw [sum_sub_distrib]
    simp [N]
    linarith
  exact (sum_le_sum fun i _ => row i).trans (by simp [N]; linarith)

#print axioms inverseBound
#print axioms contrast450

/-- Once the observational identities hold, only distances from each coherent
pair to its two constituents are needed. No entrywise error budget is assumed. -/
theorem observedContrast (A : Ω → Matrix N (Fin 8) ℝ) (R S : Matrix N N ℝ)
    (p : N → Ω → ℝ) (q : N → N → Ω → ℝ) (B δ : ℝ)
    (hB : 0 < B) (h : S * R = 1) (rows : ∀ i, ∑ j, |S i j| ≤ B)
    (diag : ∀ i, R i i = 1) (corr : ∀ i j, |R i j| ≤ 1)
    (hp : ∀ᵐ x ∂μ, 0 ≤ p 0 x) (ip : ∀ i, Integrable (p i) μ)
    (iq : ∀ i j, i ≠ j → Integrable (q i j) μ)
    (mass : ∫ x, p 0 x ∂μ = 1) (hd : 0 ≤ δ)
    (single : ∀ i, ∀ᵐ x ∂μ, (A x * (A x).transpose) i i = p i x)
    (pair : ∀ i j, i ≠ j → ∀ᵐ x ∂μ,
      (2+2*R i j)*q i j x = p i x+p j x+2*(A x * (A x).transpose) i j)
    (dist : ∀ i j, i ≠ j → (∫ x, |q i j x-p i x| ∂μ) ≤ δ ∧
      (∫ x, |q i j x-p j x| ∂μ) ≤ δ) : 1 ≤ 450*δ*B := by
  have di (i : N) : (∫ x, |p i x-p 0 x| ∂μ) ≤ 2*δ := by
    by_cases hi : i = 0
    · subst i
      simpa using (show (0:ℝ) ≤ 2*δ by positivity)
    have a : Integrable (fun x => |q i 0 x - p i x|) μ := ((iq i 0 hi).sub (ip i)).abs
    have b : Integrable (fun x => |q i 0 x - p 0 x|) μ := ((iq i 0 hi).sub (ip 0)).abs
    calc
      _ ≤ ∫ x, |q i 0 x-p i x|+|q i 0 x-p 0 x| ∂μ := by
        apply integral_mono ((ip i).sub (ip 0)).abs (a.add b)
        intro x
        simpa only [Pi.sub_apply, Pi.add_apply, abs_sub_comm (p i x) (q i 0 x)] using abs_sub_le (p i x) (q i 0 x) (p 0 x)
      _ ≤ _ := by
        rw [integral_add a b, two_mul]
        exact add_le_add (dist i 0 hi).1 (dist i 0 hi).2
  let E := fun i j x => |p 0 x * R i j - (A x * (A x).transpose) i j|
  have both (i j : N) : Integrable (E i j) μ ∧
      (∫ x, E i j x ∂μ) ≤ if i = j then 2*δ else 6*δ := by
    by_cases hij : i = j
    · subst j
      have eq : E i i =ᵐ[μ] fun x => |p i x - p 0 x| := by
        filter_upwards [single i] with x hx
        simp only [E, diag, mul_one, hx, abs_sub_comm]
      rw [if_pos rfl, integral_congr_ae eq]
      exact ⟨((ip i).sub (ip 0)).abs.congr eq.symm, di i⟩
    rw [if_neg hij]
    let r := R i j
    let g := fun x => |1+r| * |q i j x-p i x| + |r+1/2| * |p i x-p 0 x| + |p j x-p 0 x|/2
    have a : Integrable (fun x => |1+r| * |q i j x-p i x|) μ := ((iq i j hij).sub (ip i)).abs.const_mul |1+r|
    have b : Integrable (fun x => |r+1/2| * |p i x-p 0 x|) μ := ((ip i).sub (ip 0)).abs.const_mul |r+1/2|
    have c : Integrable (fun x => |p j x-p 0 x|/2) μ := ((ip j).sub (ip 0)).abs.div_const 2
    have ig : Integrable g μ := (a.add b).add c
    have le : E i j ≤ᵐ[μ] g := by
      filter_upwards [pair i j hij] with x hx
      dsimp only [E,g,r]
      rw [abs_sub_comm, mul_comm (p 0 x), polarize _ _ _ _ _ _ hx]
      apply (abs_sub _ _).trans
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply add_le_add_left
      simpa only [abs_mul] using abs_add_le ((1+R i j)*(q i j x-p i x)) ((R i j+1/2)*(p i x-p 0 x))
    have ie : Integrable (E i j) μ := by
      have aux := (((iq i j hij).const_mul (2+2*r)).sub ((ip i).add (ip j))).div_const 2
      apply (((ip 0).mul_const r).sub aux).abs.congr
      filter_upwards [pair i j hij] with x hx
      simp only [Pi.sub_apply, Pi.add_apply, E, r]
      congr 1
      linarith
    refine ⟨ie, (integral_mono_ae ie ig le).trans ?_⟩
    unfold g
    have ab : Integrable (fun x => |1+r| * |q i j x-p i x| + |r+1/2| * |p i x-p 0 x|) μ := a.add b
    rw [integral_add ab c, integral_add a b, integral_const_mul,
      integral_const_mul, integral_div]
    have h1 : |1+r| ≤ 2 := by
      have := abs_le.mp (corr i j)
      unfold r
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |r+1/2| ≤ 3/2 := by
      have := abs_le.mp (corr i j)
      unfold r
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have t := mul_le_mul (dist i j hij).1 h1 (abs_nonneg _) hd
    have u := mul_le_mul (di i) h2 (abs_nonneg _) (by positivity)
    nlinarith [di j]
  exact contrast450 A R S (p 0) B δ hB h rows hp (ip 0) mass
    (fun i j => (both i j).1) (fun i j => (both i j).2)

#print axioms observedContrast
end Ordinary
