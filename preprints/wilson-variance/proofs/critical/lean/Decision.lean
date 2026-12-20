import Critical
noncomputable section
namespace Slice.Lattice
open Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]
theorem boundedTest (T : ℕ) (b B : ℝ) (h : ℕ → ℝ)
    (scale : ∀ᶠ L in atTop, vol4 T L*(h L)^2=1)
    (budget : ∀ᶠ L in atTop, moment T L b (h L) + moment T L b (-h L) ≤ B) :
    ∀ᶠ L in atTop, chi T b L ≤ 4*(B-2) := by
  filter_upwards [scale,budget] with l a u
  have r := upperChi T l b (h l)
  rw [a,one_mul] at r
  linarith

def shiftedZ (b h : ℝ) (f : W n) :=
  avg (base (Bond n)) (density loopFace b + h • f) 1
theorem sourceRatio (b h : ℝ) (f : W n) :
    mg b h f = Real.exp (-(h*(law n b f / law n b 1))) * (shiftedZ b h f / law n b 1) := by
  let V := density (loopFace (n:=n)) b
  let c := -(h*(law n b f / law n b 1))
  have eq : tilt b h f * weight V = c.exp • ((1:W n) * weight (V+h • f)) := by
    ext x
    simp only [tilt,cen,weight,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
      ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,
      ContinuousMap.coe_mk,smul_eq_mul,mul_one,one_mul,← Real.exp_add,c]
    congr 1
    ring
  rw [mg,← mul_div_assoc]
  apply congrArg (fun t : ℝ => t / law n b 1)
  change (∫ x, (tilt b h f * weight V) x ∂base (Bond n)) =
    c.exp * ∫ x, ((1:W n) * weight (V+h • f)) x ∂base (Bond n)
  rw [eq,← integral_const_mul]
  rfl

def ratio (T L : ℕ) (b h : ℝ) :=
  (shiftedZ b h (Ymag T L) / law (box T L) b 1) *
  (shiftedZ b (-h) (Ymag T L) / law (box T L) b 1)
theorem cancelMean (T L : ℕ) (b h : ℝ) :
    ratio T L b h = moment T L b h * moment T L b (-h) := by
  unfold moment ratio
  rw [sourceRatio,sourceRatio,mul_mul_mul_comm (Real.exp _) _ (Real.exp _),
      ← Real.exp_add]
  ring_nf
  simp
theorem dominate (T L : ℕ) (b h : ℝ) :
    moment T L b h ≤ ratio T L b h ∧ moment T L b (-h) ≤ ratio T L b h := by
  rw [cancelMean]
  have a : 1 ≤ moment T L b h := floorMG .. 
  have u : 1 ≤ moment T L b (-h) := floorMG ..
  exact ⟨le_mul_of_one_le_right (by linarith) u,le_mul_of_one_le_left (by linarith) a⟩

theorem ratioLower (T L : ℕ) (b h d K : ℝ) (hd : 0 < d)
    (gap : (1+d)^2 ≤ ratio T L b h) (budget : ratio T L b (2*h) ≤ K) :
    d^2 ≤ (vol4 T L*h^2*K)*chi T b L := by
  rw [cancelMean] at gap
  obtain ⟨p,q⟩ := dominate T L b (2*h)
  by_cases a : 1+d ≤ moment T L b h
  · exact lowerChi T L b h d K hd a (by linarith [sq_nonneg (moment T L b h)])
  have u : 1 ≤ moment T L b h := floorMG ..
  have v : 1+d ≤ moment T L b (-h) := by
    by_contra! bad
    nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge a)) (sub_pos.mpr bad),
      mul_pos (sub_pos.mpr bad) (show 0 < moment T L b h by linarith),
      mul_pos (sub_pos.mpr (lt_of_not_ge a)) (show 0 < 1+d by linarith)]
  have z := lowerChi T L b (-h) d K hd v (by
    rw [mul_neg];linarith [sq_nonneg (moment T L b (-h))])
  rwa [neg_sq] at z
end Slice.Lattice
