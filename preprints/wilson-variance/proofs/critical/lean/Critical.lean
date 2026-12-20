import Bounds
noncomputable section
namespace Slice.Lattice
open Finset Filter
open scoped Classical Topology
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 120000
def box (T L : ℕ) (i : Fin 4) := if i = 3 then T+4 else L+4
instance boxNz (T L : ℕ) (i : Fin 4) : NeZero (box T L i) := by
  constructor
  unfold box
  split <;> omega
def magnetic (T L : ℕ) (p : Face (box T L)) : ℝ :=
  if p.2.val.2 ≠ 3 ∧ p.1 3 = 0 then 1 else 0
theorem supportMag (T L : ℕ) : Supported (magnetic T L) := by
  intro p h
  by_contra q
  simp [magnetic,q] at h
def Ymag (T L : ℕ) : W (box T L) := ∑ k, movedObs (magnetic T L) k
def vol4 (T L : ℕ) : ℝ := (T+4:ℝ)*(L+4:ℝ)^3
theorem volPos (T L : ℕ) : 0 < vol4 T L := by unfold vol4; positivity
def chi (T : ℕ) (b : ℝ) (L : ℕ) := energyV b (Ymag T L) / vol4 T L
def sliceChi (T : ℕ) (b : ℝ) (L : ℕ) :=
  single b (magnetic T L) / (L+4:ℝ)^3
theorem timeTransfer (T L : ℕ) (b : ℝ) :
    chi T b L ≤ (T+4:ℝ) * sliceChi T b L := by
  have u := responseCost b (magnetic T L)
  simp only [box,if_true,Nat.cast_add,Nat.cast_ofNat] at u
  change response b (magnetic T L) / vol4 T L ≤ _
  rw [div_le_iff₀ (volPos T L)]
  apply u.trans
  unfold sliceChi vol4
  field_simp
  exact le_of_eq (by ring)
theorem sliceDiverges (T : ℕ) (b : ℝ) (h : Tendsto (chi T b) atTop atTop) :
    Tendsto (sliceChi T b) atTop atTop := by
  apply tendsto_atTop.2
  intro r
  filter_upwards [tendsto_atTop.1 h ((T+4:ℝ)*r)] with l a
  exact le_of_mul_le_mul_left (a.trans (timeTransfer T l b)) (by positivity)

def moment (T L : ℕ) (b h : ℝ) := mg b h (Ymag T L)
theorem lowerChi (T L : ℕ) (b h d K : ℝ) (hd : 0 < d)
    (gap : 1+d ≤ moment T L b h)
    (budget : moment T L b (2*h) - (moment T L b h)^2 ≤ K) :
    d^2 ≤ (vol4 T L*h^2*K)*chi T b L := by
  have z := volPos T L
  refine (lowerMG b h d K (Ymag T L) hd gap budget).trans_eq ?_
  unfold chi
  field_simp
theorem upperChi (T L : ℕ) (b h : ℝ) :
    (vol4 T L*h^2)*chi T b L ≤ 4*(moment T L b h + moment T L b (-h) - 2) := by
  have z := volPos T L
  apply le_trans _ (upperMG b h (Ymag T L))
  unfold chi
  field_simp
  exact le_rfl
theorem criticalTest (T : ℕ) (b d K : ℝ) (hd : 0 < d) (h : ℕ → ℝ)
    (small : Tendsto (fun L => vol4 T L*(h L)^2*K) atTop (𝓝 0))
    (gap : ∀ᶠ L in atTop, 1+d ≤ moment T L b (h L))
    (budget : ∀ᶠ L in atTop, moment T L b (2*h L) - (moment T L b (h L))^2 ≤ K)
    (hk : 0 ≤ K) : Tendsto (chi T b) atTop atTop := by
  apply tendsto_atTop.2
  intro r
  have lim := small.mul_const r
  rw [zero_mul] at lim
  filter_upwards [gap,budget,lim.eventually (gt_mem_nhds (show 0 < d^2 by positivity))] with L g u v
  have a := lowerChi T L b (h L) d K hd g u
  have z := volPos T L
  by_contra! bad
  exact (not_lt_of_ge (a.trans (mul_le_mul_of_nonneg_left bad.le (by positivity)))) v
end Slice.Lattice
