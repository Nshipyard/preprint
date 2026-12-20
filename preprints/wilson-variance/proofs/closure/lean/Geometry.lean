import Assembly
noncomputable section
namespace Slice
open scoped Classical
open Finset
variable {P E : Type} [Fintype P] [Fintype E]

/-- Cost of an action face is the sum of ordered two-insertion real parts.
q is the real coordinate of a unit quaternion after normalizing both velocities.
The other three entries certify the normalization, including zero speed. -/
structure ActionRows (P E : Type) [Fintype P] [Fintype E] (b L G C : ℝ) where
  faces : P → Finset E
  v : E → ℝ
  q : P → E → E → ℝ
  a : P → E → E → ℝ
  d : P → E → E → ℝ
  h : P → E → E → ℝ
  unit : ∀ p i j, q p i j ^ 2 + a p i j ^ 2 + d p i j ^ 2 + h p i j ^ 2 = 1
  energy : G = ∑ i, v i ^ 2
  cost : C = b * ∑ p, ∑ i ∈ faces p, ∑ j ∈ faces p, q p i j * v i * v j
  incidence : ∀ i, ∑ p, (if i ∈ faces p then ((faces p).card : ℝ) else 0) ≤ L

theorem action {b l G C : ℝ} (a : ActionRows P E b l G C) (hb : 0 ≤ b) :
    C ≤ l*b*G := by
  classical
  conv_rhs => rw [a.energy,mul_comm l,mul_assoc]
  conv_lhs => rw [a.cost]
  apply mul_le_mul_of_nonneg_left _ hb
  have h (p : P) :
      (∑ i ∈ a.faces p, ∑ j ∈ a.faces p, a.q p i j * a.v i * a.v j) ≤
      ∑ i, (if i ∈ a.faces p then ((a.faces p).card : ℝ) else 0)*a.v i^2 := by
    have q (i j : E) : a.q p i j ^ 2 ≤ 1 := by
      nlinarith [a.unit p i j,sq_nonneg (a.a p i j),sq_nonneg (a.d p i j),sq_nonneg (a.h p i j)]
    calc
      _ ≤ ∑ i ∈ a.faces p, ∑ j ∈ a.faces p, ((a.v i^2 + a.v j^2)/2) := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        nlinarith only [sq_nonneg (a.q p i j * a.v i - a.v j),
          mul_le_mul_of_nonneg_right (q i j) (sq_nonneg (a.v i))]
      _ = _ := by
        simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
          ← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
        ring
  apply (sum_le_sum (s := univ) (fun p _ => h p)).trans
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (a.incidence i) (sq_nonneg _)

/-- Four-vector sum for each incident set, including the zeroth coordinate. -/
structure Alignment (P E : Type) [Fintype P] [Fintype E] (c : P → ℝ) (G D : ℝ) where
  edges : E → Finset P
  card : ∀ i, (edges i).card = 4
  corners : ∀ p, ∑ i, (if p ∈ edges i then (1 : ℝ) else 0) = 4
  t : E → P → Fin 4 → ℝ
  unit : ∀ i p, ∑ a, (t i p a)^2 = 1
  total : D+3*G = 3*∑ i, ∑ a, (∑ p ∈ edges i, c p * t i p a)^2

theorem alignment {c : P → ℝ} {G D : ℝ} (z : Alignment P E c G D) :
    D+3*G ≤ 48*∑ p, c p^2 := by
  classical
  have h (i : E) : (∑ a, (∑ p ∈ z.edges i, c p * z.t i p a)^2) ≤
      4*∑ p, (if p ∈ z.edges i then (1 : ℝ) else 0) * c p^2 := by
    calc
      _ ≤ ∑ a, 4 * ∑ p ∈ z.edges i, (c p * z.t i p a)^2 := by
        apply sum_le_sum
        intro a _
        have q := Finset.sum_mul_sq_le_sq_mul_sq (z.edges i) (fun _ => (1:ℝ)) (fun p => c p * z.t i p a)
        simpa [z.card] using q
      _ = _ := by
        rw [← mul_sum,sum_comm]
        simp only [mul_pow,← mul_sum,z.unit,mul_one,ite_mul,one_mul,zero_mul,
          ← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [z.total]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => h i)) (by norm_num : (0:ℝ) ≤ 3)).trans
  rw [← mul_sum,sum_comm]
  simp only [← sum_mul,z.corners,← mul_sum]
  exact le_of_eq (by ring)
end Slice
