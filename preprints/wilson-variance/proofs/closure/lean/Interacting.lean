import Free
noncomputable section
namespace Slice.Lattice
open MeasureTheory Finset
variable {E P A : Type} [Fintype E] [Fintype P] [Fintype A]

omit [Fintype E] in
theorem actionRange (faces : A → Fin 4 → E) (b : ℝ) (hb : 0 ≤ b) (x : Config E) :
    |density faces b x| ≤ b * Fintype.card A := by
  simp only [density,ContinuousMap.smul_apply,smul_eq_mul,abs_mul,
    abs_of_nonneg hb,ContinuousMap.sum_apply]
  apply mul_le_mul_of_nonneg_left _ hb
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : A, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      let q := (word (faces i) x).val
      have h : Q.ns q = 1 := ns_one _
      unfold Q.ns at h
      change |q.re| ≤ 1
      nlinarith [sq_abs q.re,sq_nonneg q.imI,sq_nonneg q.imJ,sq_nonneg q.imK]
    _ = _ := by simp

theorem tilted (V f : Obs (Config E)) (a : ℝ) (h : ∀ x, |V x| ≤ a) :
    Real.exp (-2*a) * reading (base E) 0 f ≤ reading (base E) V f := by
  let μ := base E
  have Z := partition μ V
  have Z₀ := partition μ 0
  have q : 0 ≤ avg μ 0 (f*f) := by
    rw [← (avg μ 0).map_zero]
    exact monotoneAvg μ 0 (fun x => mul_self_nonneg (f x))
  have low : Real.exp (-a)*avg μ 0 (f*f) ≤ avg μ V (f*f) := by
    change Real.exp (-a)*(∫ x, (f*f*weight (0 : Obs (Config E))) x ∂μ) ≤
      ∫ x, (f*f*weight V) x ∂μ
    rw [← integral_const_mul]
    apply integral_mono ((cint μ (f*f*weight (0 : Obs (Config E)))).const_mul _) (cint μ _)
    intro x
    simp only [weight,ContinuousMap.mul_apply,ContinuousMap.coe_mk,ContinuousMap.zero_apply,
      Real.exp_zero,mul_one]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (h x)).1) (mul_self_nonneg _)
  have high : avg μ V 1 ≤ Real.exp a * avg μ 0 1 := by
    change (∫ x, ((1 : Obs (Config E))*weight V) x ∂μ) ≤
      Real.exp a * ∫ x, ((1 : Obs (Config E))*weight (0 : Obs (Config E))) x ∂μ
    rw [one_mul,one_mul,← integral_const_mul]
    apply integral_mono (cint μ _) ((cint μ (weight (0 : Obs (Config E)))).const_mul _)
    intro x
    simp only [weight,ContinuousMap.coe_mk,ContinuousMap.zero_apply,Real.exp_zero,mul_one]
    exact Real.exp_le_exp.mpr (abs_le.mp (h x)).2
  change Real.exp (-2*a)*(avg μ 0 (f*f)/(2*avg μ 0 1)) ≤ avg μ V (f*f)/(2*avg μ V 1)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ Real.exp (-2*a)*avg μ 0 (f*f)*(2*(Real.exp a*avg μ 0 1)) := by gcongr
    _ = Real.exp (-a)*avg μ 0 (f*f)*(2*avg μ 0 1) := by
      rw [show Real.exp (-a)=Real.exp (-2*a)*Real.exp a by rw [← Real.exp_add]; ring_nf]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right low (by positivity)

theorem positiveCoupling (faces : A → Fin 4 → E) (p : P → Fin 4 → E)
    (c : P → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (inj : ∀ i, Function.Injective (p i))
    (sep : ∀ i j, i ≠ j → (∀ a, p j a ≠ p i 0) ∨ (∀ a, p j a ≠ p i 1)) :
    Real.exp (-2*(b*Fintype.card A)) * (mass c/8) ≤ wilsonLoss faces p b c := by
  rw [← uniform faces p c inj sep]
  unfold wilsonLoss
  rw [show density faces 0 = 0 by simp [density]]
  exact tilted _ _ _ (actionRange faces b hb)
end Slice.Lattice
