import Decision
noncomputable section
namespace Slice.Lattice
open Filter
open scoped Topology
set_option maxHeartbeats 1600000
theorem ratioBounded (T : ℕ) (b B : ℝ) (h : ℕ → ℝ)
    (scale : ∀ᶠ L in atTop, vol4 T L*(h L)^2=1)
    (budget : ∀ᶠ L in atTop, ratio T L b (h L) ≤ B) :
    ¬ Tendsto (chi T b) atTop atTop := by
  have u : ∀ᶠ L in atTop, moment T L b (h L) + moment T L b (-h L) ≤ 2*B := by
    filter_upwards [budget] with L v
    obtain ⟨x,y⟩ := dominate T L b (h L)
    linarith
  intro lim
  obtain ⟨L,a,r⟩ := ((boundedTest T b _ h scale u).and
    (tendsto_atTop.1 lim (4*(2*B-2)+1))).exists
  linarith

theorem ratioDiverges (T : ℕ) (b d : ℝ) (hd : 0 < d) (h : ℕ → ℝ)
    (small : Tendsto (fun L => vol4 T L*(h L)^2*ratio T L b (2*h L)) atTop (𝓝 0))
    (gap : ∀ᶠ L in atTop, (1+d)^2 ≤ ratio T L b (h L)) :
    Tendsto (chi T b) atTop atTop ∧ Tendsto (sliceChi T b) atTop atTop := by
  suffices w : Tendsto (chi T b) atTop atTop from ⟨w,sliceDiverges T b w⟩
  apply tendsto_atTop.2
  intro r
  have lim := small.mul_const r
  rw [zero_mul] at lim
  filter_upwards [gap,lim.eventually (gt_mem_nhds (show 0 < d^2 by positivity))] with L g v
  have a := ratioLower T L b (h L) d _ hd g (le_refl _)
  have z := volPos T L
  have p : 0 ≤ ratio T L b (2*h L) :=
    (zero_le_one.trans (floorMG b (2*h L) (Ymag T L))).trans (dominate T L b (2*h L)).1
  by_contra! bad
  exact (not_lt_of_ge (a.trans (mul_le_mul_of_nonneg_left bad.le (by positivity)))) v
end Slice.Lattice
