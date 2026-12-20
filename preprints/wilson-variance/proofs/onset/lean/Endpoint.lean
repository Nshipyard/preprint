import Threshold
noncomputable section
namespace Slice.Lattice
open Finset Filter
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 130000
theorem onsetChi (T L : ℕ) {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d) :
    vol4 T L * (onset T hb hd L)^2 * chi T b L ≤ 4*((1+d)^2-1) := by
  let x := onset T hb hd L
  apply (upperChi T L b x).trans
  rw [← (hit T hb hd L).2,cancelMean]
  have a : 1 ≤ moment T L b x := floorMG ..
  have u : 1 ≤ moment T L b (-x) := floorMG ..
  change 4*(moment T L b x + moment T L b (-x) - 2) ≤
    4*(moment T L b x * moment T L b (-x) - 1)
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr u)]

theorem overlapTest (T : ℕ) {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d)
    (lim : Tendsto (chi T b) atTop atTop)
    (tail : Tendsto (fun L => ratio T L b (2*onset T hb hd L) / chi T b L) atTop (𝓝 0)) :
    CriterionA T b := by
  apply (exactReduction T hb).mpr
  refine ⟨d,hd,?_⟩
  have u := tail.const_mul (4*((1+d)^2-1))
  rw [mul_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · exact Eventually.of_forall fun L =>
      (mul_nonneg (volPos T L).le (sq_nonneg _)).trans (sourceCostFloor T L b _)
  filter_upwards [tendsto_atTop.1 lim 1] with L h
  have z : 0 < chi T b L := by linarith
  have a := mul_le_mul_of_nonneg_right (onsetChi T L hb hd)
    (zero_le_one.trans (aboveOne T L b (2*onset T hb hd L)))
  simp only [sourceCost]
  rw [← mul_div_assoc,le_div_iff₀ z]
  linarith

theorem forcesChi (T : ℕ) (b : ℝ) (a : CriterionA T b) : Tendsto (chi T b) atTop atTop := by
  obtain ⟨d,hd,h,c,g⟩ := a
  exact (ratioDiverges T b d hd h c g).1

theorem faceCap (T L : ℕ) : mass (magnetic T L) ≤ (T+4:ℝ)*(L+4:ℝ)^3*16 := by
  have a : Fintype.card (Sites (box T L)) = (T+4)*(L+4)^3 := by
    simp only [Sites,Fintype.card_pi,ZMod.card,Fin.prod_univ_succ]
    change (L+4)*((L+4)*((L+4)*((T+4)*1))) = _
    ring
  have u : Fintype.card (Face (box T L)) ≤ (T+4)*(L+4)^3*16 := by
    unfold Face
    rw [Fintype.card_prod,a]
    apply Nat.mul_le_mul_left
    exact le_trans (Fintype.card_subtype_le _) (by norm_num)
  unfold mass
  apply le_trans (b:=∑ _p : Face (box T L), (1:ℝ))
  · apply sum_le_sum
    intro p _
    unfold magnetic
    split <;> norm_num
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact_mod_cast u
theorem haarNoA (T : ℕ) : ¬ CriterionA T 0 := by
  intro a
  obtain ⟨L,h⟩ := (tendsto_atTop.1 (forcesChi T 0 a) (4*(T+4:ℝ)^2+1)).exists
  have size (i : Fin 4) : 4 ≤ box T L i := by unfold box;split <;> omega
  have u := haarUpper size (magnetic T L)
  have s : sliceChi T 0 L ≤ 4*(T+4:ℝ) := by
    rw [sliceChi,div_le_iff₀ (by positivity)]
    linarith [faceCap T L]
  have r := mul_le_mul_of_nonneg_left s (by positivity : (0:ℝ) ≤ T+4)
  linarith [timeTransfer T L 0]
end Slice.Lattice
