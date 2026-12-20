import Excess
noncomputable section
namespace Slice.Lattice
open Set
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 130000
theorem contractMG (T L : ℕ) (b h t : ℝ) (p : 0 ≤ t) (q : t ≤ 1) :
    moment T L b (t*h) ≤ t * moment T L b h + (1-t) := by
  have u := (convexMG b (Ymag T L)).2 (mem_univ h) (mem_univ 0) p (sub_nonneg.mpr q)
    (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,mgZero,mul_one] at u
  exact u
theorem contractRatio (T L : ℕ) (b h t : ℝ) (p : 0 ≤ t) (q : t ≤ 1) :
    ratio T L b (t*h)-1 ≤ t*(ratio T L b h-1) := by
  have a := contractMG T L b h t p q
  have c := contractMG T L b (-h) t p q
  rw [mul_neg] at c
  have i : 1 ≤ moment T L b h := floorMG ..
  have j : 1 ≤ moment T L b (-h) := floorMG ..
  have k : 1 ≤ moment T L b (-(t*h)) := floorMG ..
  have l : 1 ≤ moment T L b (t*h) := floorMG ..
  have u := mul_le_mul a c (zero_le_one.trans k) (zero_le_one.trans (l.trans a))
  rw [cancelMean,cancelMean]
  linarith [mul_nonneg (mul_nonneg p (sub_nonneg.mpr q))
    (mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr j))]
theorem strictRatio (T L : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    StrictMonoOn (ratio T L b) (Ici 0) := by
  intro x hx y _ xy
  have h : 0 ≤ x := hx
  have hy := h.trans_lt xy
  have p := contractRatio T L b y (x/y) (div_nonneg h hy.le) (by rw [div_le_iff₀ hy,one_mul];exact xy.le)
  rw [div_mul_cancel₀ _ hy.ne'] at p
  have z : 0 < ratio T L b y-1 := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) (productFloor T L b y hb)) (denomPos hb).le
  linarith [mul_lt_of_lt_one_left z (show x/y < 1 by rwa [div_lt_iff₀ hy,one_mul])]
theorem crossing (T L : ℕ) (b a : ℝ) (hb : 0 ≤ b) (ha : 1 < a) :
    ∃! x : ℝ, 0 < x ∧ ratio T L b x = a := by
  let u := Real.sqrt (denom b * (a-1) / (2*(L+4:ℝ)^3))
  have dp := denomPos hb
  have v : 0 ≤ u := Real.sqrt_nonneg _
  have hi : a ≤ ratio T L b u := by
    have p := productFloor T L b u hb
    unfold u at p
    rw [Real.sq_sqrt (by have := sub_pos.mpr ha; positivity),
        mul_div_cancel₀ _ (by positivity)] at p
    exact le_of_sub_nonneg (le_of_mul_le_mul_left (by linarith :
      denom b * 0 ≤ denom b * (ratio T L b u - a)) dp)
  obtain ⟨x,hx,r⟩ := intermediate_value_Icc v (ratioCont T L b).continuousOn
    (show a ∈ Icc _ _ from ⟨by rw [ratioZero]; exact ha.le,hi⟩)
  have xp : 0 < x := hx.1.lt_of_ne (by intro e; rw [← e,ratioZero] at r; linarith)
  exact ⟨x,⟨xp,r⟩,fun y h => (strictRatio T L hb).injOn h.1.le xp.le (h.2.trans r.symm)⟩
end Slice.Lattice
