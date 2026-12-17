import Laplace

open MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Detection
def termK (C : ℝ → ℝ) (t : ℝ) (j : ℕ) := lossK C (2^j*t) / 2^(j+1)

theorem telescope (C : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, termK C t j = slope C t - slope C (2^n*t)/2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, termK, lossK, pow_succ, show 2*((2:ℝ)^n*t)=2^n*2*t by ring]
    ring

variable {ν : Measure ℝ} {t : ℝ}
theorem dyadic_sum (h : Spectrum ν) (ht : 0 < t) :
    HasSum (termK (Ctime ν) t) (slope (Ctime ν) t - t/log 2 * edge ν) := by
  have pos (n : ℕ) : 0 ≤ termK (Ctime ν) t n :=
    div_nonneg (loss_nonneg h (by positivity)) (by positivity)
  apply (hasSum_iff_tendsto_nat_of_nonneg pos _).2
  have hn : Tendsto (fun n : ℕ => (2:ℝ)^n*t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const ht
  have hl : 0 < log 2 := log_pos (by norm_num)
  apply (tendsto_const_nhds.sub (((mass_limit h).comp hn).const_mul (t/log 2))).congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply, telescope, mass]
  field_simp

theorem proposition_five (h : Spectrum ν) (ht : 0 < t) :
    edge ν = log 2 / t * (slope (Ctime ν) t - ∑' j, termK (Ctime ν) t j) ∧
    (∀ j, 0 ≤ termK (Ctime ν) t j) ∧
    (∀ B : ℝ, (∀ j : ℕ, lossK (Ctime ν) (2^j*t) ≤ B) →
      log 2/t * (slope (Ctime ν) t - B) ≤ edge ν) := by
  have hsum := dyadic_sum h ht
  have hl : 0 < log 2 := log_pos (by norm_num)
  have he : edge ν = log 2 / t * (slope (Ctime ν) t - ∑' j, termK (Ctime ν) t j) := by
    rw [hsum.tsum_eq, sub_sub_cancel]
    field_simp
  refine ⟨he,fun j => div_nonneg (loss_nonneg h (by positivity)) (by positivity),?_⟩
  intro B hb
  have bound : HasSum (fun j : ℕ => B / 2^(j+1)) B := by
    have HG := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2<1)).mul_left (B/2)
    rw [show B/2*(1-1/2:ℝ)⁻¹=B by ring] at HG
    have eq : (fun j : ℕ => B/2^(j+1)) = fun j => B/2*(1/2:ℝ)^j := by
      funext j
      rw [pow_succ, div_pow, one_pow]
      ring
    rw [eq]
    exact HG
  have le := hasSum_le (fun j => div_le_div_of_nonneg_right (hb j)
    (by positivity : (0:ℝ) ≤ 2^(j+1))) hsum bound
  rw [he]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hsum.tsum_eq.trans_le le) _) (by positivity)

theorem shift_slope (C : ℝ → ℝ) (d : ℝ) (h1 : 0 < C t) (h2 : 0 < C (2*t)) :
    slope (fun u => exp (-d*u)*C u) t = slope C t + d*t/log 2 := by
  unfold slope
  rw [log_div (mul_pos (exp_pos _) h1).ne' (mul_pos (exp_pos _) h2).ne',
    log_mul (exp_pos _).ne' h1.ne',log_mul (exp_pos _).ne' h2.ne',
    log_exp,log_exp,log_div h1.ne' h2.ne']
  ring

theorem shift_loss (C : ℝ → ℝ) (d : ℝ) (h1 : 0 < C t) (h2 : 0 < C (2*t))
    (h4 : 0 < C (2*(2*t))) : lossK (fun u => exp (-d*u)*C u) t = lossK C t := by
  rw [lossK, shift_slope C d h1 h2, shift_slope C d h2 h4,lossK]
  ring
#print axioms dyadic_sum
#print axioms proposition_five
#print axioms shift_loss
end Detection
