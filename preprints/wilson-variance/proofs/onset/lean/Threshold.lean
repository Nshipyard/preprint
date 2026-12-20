import Crossing
noncomputable section
namespace Slice.Lattice
open Set Filter
open scoped Topology
set_option maxHeartbeats 1300000
theorem level {d : ℝ} (hd : 0 < d) : 1 < (1+d)^2 := by nlinarith
variable (T : ℕ) {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d)
def onset (L : ℕ) := Classical.choose (crossing T L b _ hb (level hd)).exists
theorem hit (L : ℕ) :
    0 < onset T hb hd L ∧ ratio T L b (onset T hb hd L) = (1+d)^2 :=
  Classical.choose_spec (crossing T L b _ hb (level hd)).exists
theorem scaleCap (L : ℕ) :
    2*(L+4:ℝ)^3*(onset T hb hd L)^2 ≤ denom b * ((1+d)^2-1) := by
  simpa only [(hit T hb hd L).2] using productFloor T L b (onset T hb hd L) hb
theorem evenRatio (L : ℕ) (b h : ℝ) : ratio T L b |h| = ratio T L b h := by
  rcases le_total 0 h with t|t
  · rw [abs_of_nonneg t]
  rw [abs_of_nonpos t,cancelMean,neg_neg,mul_comm,cancelMean]
def sourceCost (L : ℕ) (b h : ℝ) := vol4 T L*h^2*ratio T L b (2*h)
theorem aboveOne (L : ℕ) (b h : ℝ) : 1 ≤ ratio T L b h :=
  (floorMG b h (Ymag T L)).trans (dominate T L b h).1
theorem sourceCostFloor (L : ℕ) (b h : ℝ) : vol4 T L*h^2 ≤ sourceCost T L b h :=
  le_mul_of_one_le_right (mul_nonneg (volPos T L).le (sq_nonneg h)) (aboveOne T L b _)
theorem first (L : ℕ) (h : ℝ) (gap : (1+d)^2 ≤ ratio T L b h) :
    onset T hb hd L ≤ |h| := by
  by_contra! bad
  have u := strictRatio T L hb (show |h| ∈ Ici 0 from abs_nonneg h)
    (show onset T hb hd L ∈ Ici 0 from (hit T hb hd L).1.le) bad
  rw [evenRatio,(hit T hb hd L).2] at u
  exact u.not_ge gap
theorem minimal (L : ℕ) (h : ℝ) (gap : (1+d)^2 ≤ ratio T L b h) :
    sourceCost T L b (onset T hb hd L) ≤ sourceCost T L b h := by
  have p := first T hb hd L h gap
  have u := (hit T hb hd L).1
  have w : ratio T L b (2*onset T hb hd L) ≤ ratio T L b (2*h) := by
    rw [← evenRatio T L b (2*h), abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (strictRatio T L hb).monotoneOn (show (0:ℝ) ≤ 2*onset T hb hd L by positivity)
      (show (0:ℝ) ≤ 2*|h| by positivity) (by linarith)
  have v := pow_le_pow_left₀ u.le p 2
  rw [sq_abs] at v
  exact mul_le_mul (mul_le_mul_of_nonneg_left v (volPos T L).le) w
    (zero_le_one.trans (aboveOne T L b _)) (mul_nonneg (volPos T L).le (sq_nonneg _))
def CriterionA (b : ℝ) :=
  ∃ d : ℝ, 0 < d ∧ ∃ h : ℕ → ℝ,
    Tendsto (fun L => sourceCost T L b (h L)) atTop (𝓝 0) ∧
    ∀ᶠ L in atTop, (1+d)^2 ≤ ratio T L b (h L)
theorem exactReduction :
    CriterionA T b ↔ ∃ d : ℝ, ∃ hd : 0 < d,
      Tendsto (fun L => sourceCost T L b (onset T hb hd L)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨a,ha,h,lim,gap⟩
    refine ⟨a,ha,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_⟩
    · exact Eventually.of_forall fun L =>
        (mul_nonneg (volPos T L).le (sq_nonneg _)).trans (sourceCostFloor T L b _)
    filter_upwards [gap] with L g
    exact minimal T hb ha L _ g
  rintro ⟨a,ha,lim⟩
  exact ⟨a,ha,onset T hb ha,lim,Eventually.of_forall fun L => (hit T hb ha L).2.ge⟩
end Slice.Lattice
