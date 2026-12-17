import Cubic

/-! Explicit independent arithmetic witness. Each panel starts with 1210 equally bright lights. -/
namespace Detection
noncomputable section

def panelA (k : ℕ) : ℝ :=
  (418 * (1/8)^k + 792 * (1/2)^k) / 1210

def panelB (k : ℕ) : ℝ :=
  (131 * (0:ℝ)^k + 958 * (3/8)^k + 121 * (3/4)^k) / 1210

def readout (k : ℕ) := (panelA k + panelB k) / 2

theorem witness :
    panelA 0 = 1 ∧ panelB 0 = 1 ∧ (121:ℝ)/1210 = 1/10 ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      |panelA k - readout k| = 7/9680 ∧ |panelB k - readout k| = 7/9680 ∧
      |panelA k - readout k| ≤ 1/1000 ∧ |panelB k - readout k| ≤ 1/1000 := by
  refine ⟨by norm_num [panelA], by norm_num [panelB], by norm_num, ?_⟩
  intro k hk hu
  interval_cases k <;> norm_num [readout, panelA, panelB, abs_of_neg, abs_of_pos]

#print axioms witness
end
end Detection
