import Haar
noncomputable section
namespace Slice
open MeasureTheory Finset
variable {Ω : Type} [TopologicalSpace Ω]
variable {I : Type} [Fintype I]

/-- V is the log density. Each direction rotates one link.
u is the part linear in that link, repeated over its three axes. -/
structure Jet (r : I → Flow Ω) (V : Obs Ω) (B : I → Obs Ω) (f : Obs Ω) where
  g : I → Obs Ω
  u : I → Obs Ω
  C : I → Obs Ω
  h : I → I → Obs Ω
  w : I → I → Obs Ω
  first : ∀ i, Along (r i) f (g i)
  active : ∀ i, Along (r i) (u i) (g i)
  second : ∀ i, Along (r i) (g i) (-u i)
  mixed : ∀ i j, (h i j = 0 ∧ w i j = 0) ∨
    (Along (r j) (g i) (h i j) ∧ Along (r j) (h i j) (-w i j))
  scoreDiff : ∀ i, Along (r i) (∑ j, (u j - g j * B j))
    (3*g i + u i*B i + C i + ∑ j, (w i j - h i j * B j))

variable {r : I → Flow Ω} {V f : Obs Ω} {B : I → Obs Ω}
namespace Jet
variable (J : Jet r V B f)
def Y := ∑ i, (J.u i - J.g i * B i)
def energy := ∑ i, J.g i * J.g i
def diagonal := ∑ i, J.u i * J.u i
def mixedSq := ∑ i, ∑ j, J.h i j * J.h i j
def curvature := ∑ i, J.g i * J.C i

variable [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable (μ : Measure Ω) [IsFiniteMeasure μ] (inv : ∀ i, Invariant μ (r i))
  (v : ∀ i, Along (r i) V (B i))
include inv v
theorem test (a : Obs Ω) (b : I → Obs Ω) (d : ∀ i, Along (r i) a (b i)) :
    avg μ V (a*J.Y) = avg μ V (∑ i, b i * J.g i) := by
  unfold Y
  rw [mul_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  simpa only [neg_neg] using along_score (inv i) (v i) (d i) (J.second i)

theorem oneMixed (i j : I) :
    avg μ V (J.g i * (J.w i j - J.h i j * B j)) = avg μ V (J.h i j * J.h i j) := by
  rcases J.mixed i j with ⟨zero,z⟩|⟨d,d'⟩
  · simp only [zero,z,zero_mul,sub_zero,mul_zero]
  simpa only [neg_neg] using along_score (inv j) (v j) d d'

theorem oneSelf (i : I) :
    avg μ V (J.g i * (3*J.g i + J.u i * B i + J.C i)) =
      2 * avg μ V (J.g i * J.g i) + avg μ V (J.u i * J.u i) + avg μ V (J.g i * J.C i) := by
  have a := along_score (inv i) (v i) (J.active i) (J.second i)
  rw [neg_neg] at a
  rw [show J.g i * (3*J.g i + J.u i * B i + J.C i) =
       (2:ℝ) • (J.g i * J.g i) + J.u i * J.u i + J.g i * J.C i +
       (J.g i * J.g i - J.u i * (J.u i - J.g i * B i)) by
         ext x; simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
           ContinuousMap.mul_apply, ContinuousMap.sub_apply]; rw [show (3 : Obs Ω) x = 3 by rfl]; ring,
       map_add,map_sub,a,sub_self,add_zero,map_add,map_add,map_smul,smul_eq_mul]

theorem identity :
    avg μ V (J.Y*J.Y) = 2 * avg μ V J.energy + avg μ V J.diagonal +
        avg μ V J.curvature + avg μ V J.mixedSq := by
  rw [J.test μ inv v J.Y _ J.scoreDiff]
  unfold energy diagonal curvature mixedSq
  simp only [map_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_comm _ (J.g i),mul_add,mul_sum,map_add,J.oneSelf μ inv v,map_sum]
  congr 1
  exact sum_congr rfl fun j _ => J.oneMixed μ inv v i j

theorem estimate (A D : ℝ)
    (diag : avg μ V J.diagonal + avg μ V J.mixedSq ≤ D)
    (force : avg μ V J.curvature ≤ A * avg μ V J.energy) :
    (avg μ V J.energy)^2 ≤ avg μ V (f*f) * (D+(2+A)*avg μ V J.energy) := by
  have mon := monotoneAvg μ V
  have nn : 0 ≤ avg μ V (f*f) := by
    rw [← map_zero (avg μ V)]
    exact mon (fun x => mul_self_nonneg (f x))
  have c := squareCS (avg μ V) mon f J.Y
  rw [J.test μ inv v _ _ J.first,J.identity μ inv v] at c
  apply c.trans
  apply mul_le_mul_of_nonneg_left _ nn
  linarith
end Jet
end Slice
