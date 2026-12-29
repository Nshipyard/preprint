import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace Tick
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem telescope (p : ℕ → H) (k : ℕ)
    (h : ∀ i < k, inner ℝ (p i) (p (i+2)) = ‖p (i+1)‖^2)
    (h0 : ‖p (k+1)‖ = ‖p 0‖) (h1 : ‖p k‖ = ‖p 1‖) :
    ∑ i ∈ range k, ‖p i - p (i+2)‖^2 = 2*(‖p 0‖^2-‖p 1‖^2) := by
  let d (i : ℕ) := ‖p i‖^2-‖p (i+1)‖^2
  calc
    _ = ∑ i ∈ range k, (d i - d (i+1)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [norm_sub_sq_real, h i (mem_range.mp hi)]
      unfold d
      ring
    _ = d 0 - d k := sum_range_sub' d k
    _ = _ := by unfold d; rw [h0,h1]; ring

theorem physical (p : ℕ → H) (k : ℕ)
    (h : ∀ i < k, inner ℝ (p i) (p (i+2)) = ‖p (i+1)‖^2)
    (h0 : ‖p (k+1)‖ = ‖p 0‖) (h1 : ‖p k‖ = ‖p 1‖)
    (n η : ℝ) (_hn : 0 < n)
    (paid : 2*η*‖p 0‖^2 ≤ n * ∑ i ∈ range k, ‖p i - p (i+2)‖^2) :
    η*‖p 0‖^2 ≤ n*(‖p 0‖^2-‖p 1‖^2) := by
  rw [telescope p k h h0 h1] at paid
  linarith

theorem paired (x y : ℝ) (k : ℕ) (h : 0 < x) (l : x < y) (hk : 0 < k) :
    0 < (y-x)*(y^k-x^k) := by
  exact mul_pos (sub_pos.mpr l) (sub_pos.mpr (pow_lt_pow_left₀ l h.le hk.ne'))

theorem pairFloor (u v w : ℝ) (hu : 0 ≤ u) (_hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : 2*w ≤ 1) (a : 1 ≤ 2*u) (b : 1 ≤ 2*v) :
    1 ≤ 6*(u*v/(1+w)) := by
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 1+w)]
  nlinarith
end Tick
#print axioms Tick.telescope
#print axioms Tick.physical
#print axioms Tick.paired
#print axioms Tick.pairFloor

namespace Tick
open Filter Topology
theorem rawVanish {d n : ℕ → ℝ} {b : ℝ}
    (hn : Tendsto n atTop atTop)
    (hp : Tendsto (fun i => n i * d i) atTop (𝓝 b)) :
    Tendsto d atTop (𝓝 0) := by
  have h := hp.div_atTop hn
  apply h.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact mul_div_cancel_left₀ _ hi.ne'

theorem cancellation (X Y : ℝ) (u : ℝ) (t : ℝ)
    (hu : 0 < u) (h : |X-Y| ≤ u*t) :
    X/u ≤ Y/u+t := by
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hu]
  linarith [(abs_le.mp h).2]
end Tick
#print axioms Tick.rawVanish
#print axioms Tick.cancellation
