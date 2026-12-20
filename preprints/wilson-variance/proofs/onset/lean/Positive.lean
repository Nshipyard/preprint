import Slicing
noncomputable section
namespace Slice.Lattice
open Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
def denom (b : ℝ) := (7/2+6*b)*(143/4+82*b)
theorem repeatedLower {n : Fin 4 → ℕ} [∀ i, NeZero (n i)] (size : ∀ i, 4 ≤ n i)
    (c : Face n → ℝ) (hc : Supported c) (b : ℝ) (hb : 0 ≤ b) :
    8 * mass c ≤ denom b * response b c := by
  have h : OnSet c (spatial n 0) := by
    intro p hp
    by_contra bad
    exact hp (spa.mpr ⟨(hc p bad).1,Or.inl (hc p bad).2⟩)
  let A := cen b (∑ k,movedObs c k)
  have q := exteriorEstimate (torusLayout size 0) (torusWords size) h hb A (centeredAway c hc b)
  have eq : (∑ p : Face n, pot b (fun q => trace (loopFace q)) p) =
          density (loopFace (n:=n)) b := by
    simp only [density,Finset.smul_sum,pot,scale]
  unfold av at q
  rw [eq] at q
  change 8 * mass c ≤ denom b * (law n b (A*A) / law n b 1)
  rw [← mul_div_assoc,le_div_iff₀ (show 0 < law n b 1 from partition _ _),mul_assoc]
  exact q

abbrev Grid (L : ℕ) := Fin 3 → ZMod (L+4)
def site0 (T L : ℕ) (x : Grid L) : Sites (box T L) := fun i =>
  if h : i = 3 then 0 else
    cast (congrArg ZMod (show L+4 = box T L i by simp [box,h])) (x ⟨i.val,by omega⟩)
theorem recover (T L : ℕ) (x y : Grid L) (h : site0 T L x = site0 T L y) : x=y := by
  funext i
  have v := congrFun h (Fin.castSucc i)
  fin_cases i <;> simpa [site0,box] using v
def selectFace (T L : ℕ) (x : Grid L) : Face (box T L) :=
  (site0 T L x,⟨(0,1),by decide⟩)
theorem massLower (T L : ℕ) : (L+4:ℝ)^3 ≤ mass (magnetic T L) := by
  have inj : Function.Injective (selectFace T L) := fun x y h =>
    recover T L x y (congrArg Prod.fst h)
  have r (x : Grid L) : magnetic T L (selectFace T L x) = 1 := by
    simp [magnetic,selectFace,site0]
  unfold mass
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image (selectFace T L))) (fun i _ _ => sq_nonneg _))
  rw [sum_image inj.injOn]
  simp [r,Grid,ZMod.card]
theorem magneticLower (T L : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    8*(L+4:ℝ)^3 ≤ denom b * energyV b (Ymag T L) := by
  have size (i : Fin 4) : 4 ≤ box T L i := by unfold box;split <;> omega
  exact (mul_le_mul_of_nonneg_left (massLower T L) (by norm_num : (0:ℝ) ≤ 8)).trans
    (repeatedLower size _ (supportMag T L) b hb)
end Slice.Lattice
