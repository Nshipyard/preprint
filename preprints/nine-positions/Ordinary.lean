import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Ordinary
open Matrix Finset
abbrev N := Fin 9

theorem hidden (A : Matrix N (Fin 8) ℝ) :
    ∃ v : N → ℝ, v ≠ 0 ∧ (A * A.transpose) *ᵥ v = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mpr
  by_contra h
  have hu := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  have b := (Matrix.rank_mul_le_left A A.transpose).trans A.rank_le_card_width
  rw [hu] at b
  simp [N] at b

theorem rankCost (A : Matrix N (Fin 8) ℝ) (R : Matrix N N ℝ) (p c : ℝ)
    (hp : 0 ≤ p)
    (lower : ∀ v : N → ℝ, ∀ i, (∀ j, |v j| ≤ |v i|) →
      c * |v i| ≤ |(R *ᵥ v) i|) :
    p*c ≤ ∑ i, ∑ j, |p*R i j - (A * A.transpose) i j| := by
  obtain ⟨v,hv,ker⟩ := hidden A
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |v j|) univ_nonempty
  have hi' (j) : |v j| ≤ |v i| := hi j (mem_univ j)
  have hpos : 0 < |v i| := by
    by_contra! h
    apply hv
    funext j
    exact abs_nonpos_iff.mp ((hi' j).trans h)
  let M := A * A.transpose
  have eq : p * ((R *ᵥ v) i) = ∑ j, (p*R i j - M i j)*v j := by
    have z : ∑ j, M i j * v j = 0 := congrFun ker i
    simp only [sub_mul, sum_sub_distrib, z, sub_zero, mulVec, dotProduct, mul_sum, mul_assoc]
  apply le_of_mul_le_mul_right _ hpos
  calc
    p*c*|v i| ≤ |p*((R *ᵥ v) i)| := by
      rw [mul_assoc,abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (lower v i hi') hp
    _ ≤ ∑ j, |(p*R i j-M i j)*v j| := by rw [eq]; exact abs_sum_le_sum_abs _ _
    _ ≤ (∑ j, |p*R i j-M i j|)*|v i| := by
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hi' j) (abs_nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hpos.le
      exact single_le_sum (f := fun k => ∑ j, |p*R k j-M k j|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)

theorem inverseCost (A : Matrix N (Fin 8) ℝ) (R : Matrix N N ℝ) (p c : ℝ)
    (hp : 0 ≤ p)
    (lower : ∀ v : N → ℝ, ∀ i, (∀ j, |v j| ≤ |v i|) →
      ∃ k, c * |v i| ≤ |(R *ᵥ v) k|) :
    p*c ≤ ∑ i, ∑ j, |p*R i j - (A * A.transpose) i j| := by
  obtain ⟨v,hv,ker⟩ := hidden A
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |v j|) univ_nonempty
  have hi' (j) : |v j| ≤ |v i| := hi j (mem_univ j)
  have hpos : 0 < |v i| := by
    by_contra! h
    apply hv
    funext j
    exact abs_nonpos_iff.mp ((hi' j).trans h)
  obtain ⟨k,hk⟩ := lower v i hi'
  let M := A * A.transpose
  have eq : p * ((R *ᵥ v) k) = ∑ j, (p*R k j - M k j)*v j := by
    have z : ∑ j, M k j * v j = 0 := congrFun ker k
    simp only [sub_mul, sum_sub_distrib, z, sub_zero, mulVec, dotProduct, mul_sum, mul_assoc]
  apply le_of_mul_le_mul_right _ hpos
  calc
    p*c*|v i| ≤ |p*((R *ᵥ v) k)| := by
      rw [mul_assoc,abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left hk hp
    _ ≤ ∑ j, |(p*R k j-M k j)*v j| := by rw [eq]; exact abs_sum_le_sum_abs _ _
    _ ≤ (∑ j, |p*R k j-M k j|)*|v i| := by
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hi' j) (abs_nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hpos.le
      exact single_le_sum (f := fun k => ∑ j, |p*R k j-M k j|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ k)

#print axioms inverseCost
#print axioms hidden
#print axioms rankCost

theorem polarize (a b u p r q : ℝ) (h : (2+2*r)*q=a+b+2*u) :
    u-r*p = (1+r)*(q-a)+(r+1/2)*(a-p)-(b-p)/2 := by linarith

theorem total (x y d : ℝ) (h : 1/2 ≤ 9*x+72*y) (i : x ≤ 2*d) (j : y ≤ 6*d) :
    1/900 ≤ d := by linarith

#print axioms polarize
#print axioms total

theorem weighted (x y z : ℝ) (h : |z| ≤ x*y) :
    z^2 ≤ |z| *(x*y) := by
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg z)

theorem frameAverage (d r u l k : ℝ)
    (upper : u ≤ r + d + 2*r)
    (lower : 1-d ≤ l)
    (budget : l ≤ 8*u + 7*k) :
    1 ≤ 9*d + 24*r + 7*k := by linarith

theorem finiteNine (d u l : ℝ)
    (upper : u ≤ 1/256+(1+1/256)*d)
    (lower : 1-d ≤ l)
    (budget : l ≤ 8*u + 7/8) :
    3/289 ≤ d := by linarith

#print axioms weighted
#print axioms frameAverage
#print axioms finiteNine
end Ordinary
