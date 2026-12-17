import Gapless
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.IntervalCases

open MeasureTheory Set
noncomputable section
namespace Detection

def uniformMoment (s : ℝ) (k : ℕ) :=
  (1 - s^(k+1)) / (k+1:ℝ) / (1-s)

theorem uniform_moment {s : ℝ} (hs : s < 1) (k : ℕ) :
    moment (ProbabilityTheory.cond volume (Ioc s 1)) k = uniformMoment s k := by
  unfold moment ProbabilityTheory.cond uniformMoment
  rw [integral_smul_measure,Real.volume_Ioc,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hs.le),smul_eq_mul,
    ← intervalIntegral.integral_of_le hs.le,integral_pow,one_pow]
  ring

theorem two_lags {k : ℕ} (hk : k ≤ 2) :
    let a : ℝ := (1/8)^k
    let b : ℝ := (1/4)^k
    let c : ℝ := (3/8)^k
    (a+b+c)/3 = (89/300)*a+(5/12)*b+(83/300)*c+uniformMoment 0 k/100 ∧
    (a+b+c)/3 = if k = 0 then 1 else if k = 1 then 1/4 else 7/96 := by
  interval_cases k <;> norm_num [uniformMoment]

theorem three_lags {k : ℕ} (hk : k ≤ 3) :
    let a : ℝ := 0^k
    let b : ℝ := (1/8)^k
    let c : ℝ := (3/8)^k
    let d : ℝ := (1/2)^k
    4/9*b + 5/9*d = 5/27*a + 20/27*c + 2/27*(3/4)^k ∧
    133/486*b + 521/1944*d = 229/1944*a + 197/486*c + uniformMoment (3/4) k/54 ∧
    (133:ℝ)/486 + 521/1944 + 11/24 = 1 ∧
    (229:ℝ)/1944 + 197/486 + 1/54 + 11/24 = 1 := by
  interval_cases k <;> norm_num [uniformMoment]

theorem first_lag : (∀ k : ℕ, k < 6 → (1:ℝ)/10*(3/4)^k < (1/2)^k) ∧
    (1:ℝ)/10*(3/4)^6 > (1/2)^6 := by
  constructor
  · intro k hk
    interval_cases k <;> norm_num
  · norm_num

#print axioms uniform_moment
#print axioms two_lags
#print axioms three_lags
#print axioms first_lag
end Detection
