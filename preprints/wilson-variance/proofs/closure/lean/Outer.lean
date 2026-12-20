import Floor
noncomputable section
namespace Slice.Lattice
open scoped Classical
open Finset MeasureTheory Quaternion
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
variable {E P : Type}
variable {s : E → Finset P} {z f : P → Fn E} {S : Finset E} {β : ℝ}
variable {B : Finset P} {c : P → ℝ}
def touch (s : E → Finset P) (S : Finset E) (p : P) := S.filter (fun e => p ∈ s e)
structure Layout (s : E → Finset P) (B : Finset P) (S : Finset E) : Prop where
  cap : Cap s S 19
  four : ∀ p ∈ B, (touch s S p).card = 4
  load : ∀ e ∈ S, (patch s B e).card ≤ 4
  unique : ∀ e ∈ S, ∀ d ∈ S, e≠d → (↑(s e ∩ s d) : Set P).Subsingleton
  matching : ∀ e ∈ S, ∃ o, Matching s e B o

def OnSet (c : P → ℝ) (B : Finset P) := ∀ p ∉ B, c p = 0
theorem exchange (s : E → Finset P) (S : Finset E) (B : Finset P)
    (v : P → ℝ) :
    (∑ e ∈ S, ∑ p ∈ patch s B e, v p) =
    ∑ p ∈ B, (touch s S p).card * v p := by
  have h (e : E) : patch s B e = B.filter (fun p => p ∈ s e) := by ext; simp [patch,and_comm]
  simp_rw [h,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl

theorem part_bound (w : Words s z) (hc : OnSet c B) (x : Config E) (e : E)
    (load : (patch s B e).card ≤ 4) :
    (part s (scale c z) e x)^2 + speed s (scale c z) x e ≤ 4*budget s c B e := by
  have h : part s (scale c z) e = ∑ p ∈ patch s B e, scale c z p := by
    symm
    apply sum_subset (show patch s B e ⊆ s e from inter_subset_left)
    intro p hp n
    have k := hc p (fun t => n (mem_inter.mpr ⟨hp,t⟩))
    simp [scale,k]
  have single (y : Config E) : (part s (scale c z) e y)^2 ≤
      4 * ∑ p ∈ patch s B e, c p ^ 2 * z p y ^ 2 := by
    rw [h,ContinuousMap.sum_apply]
    have q := sum_mul_sq_le_sq_mul_sq (patch s B e) (fun _ => (1:ℝ)) (fun p => c p*z p y)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,mul_pow] at q
    simp only [scale,ContinuousMap.smul_apply,smul_eq_mul]
    exact q.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast load) (sum_nonneg
      fun p _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  apply le_trans (add_le_add (single x)
    (sum_le_sum (s:=univ) (fun a _ => single (move e (basisG a) x))))
  rw [← mul_sum,sum_comm (s:=univ),← mul_add,← sum_add_distrib]
  apply le_of_eq
  unfold budget
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [← mul_sum,← mul_add]
  have fr := unit_frame (w.unit _ _ (mem_inter.mp hp).1) x
  simp only [T,ContinuousMap.coe_mk] at fr
  rw [fr]; ring

theorem cross_bound (w : Words s z) (e d : E) (ne : e≠d) (x : Config E)
    (un : (↑(s e ∩ s d) : Set P).Subsingleton) (c : P → ℝ) :
    crossSq s (scale c z) x e d ≤ ∑ p ∈ s e ∩ s d, 3*c p^2 := by
  rw [crossSq,if_neg ne]
  rcases (s e ∩ s d).eq_empty_or_nonempty with emp|⟨p,hp⟩
  · simp [mix,T,both,emp]
  have eq : s e ∩ s d = {p} := by
    ext q
    simp only [mem_singleton]
    exact ⟨fun h => un h hp,fun h => h.symm ▸ hp⟩
  have h := w.unit e p (mem_inter.mp hp).1
  have k := block h (w.unit d p (mem_inter.mp hp).2) ne.symm x
  have m : (∑ a, ∑ b, (mix s (scale c z) e a d b x)^2) =
      (c p)^2 * (2+z p x^2) := by
    rw [← k]
    simp only [mix,T,both,eq,sum_singleton,scale,ContinuousMap.coe_mk,
      ContinuousMap.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
  rw [m,eq,sum_singleton]
  nlinarith [mul_le_mul_of_nonneg_left (h.sq x) (sq_nonneg (c p))]

theorem row_bound (w : Words s z) (l : Layout s B S) (hc : OnSet c B)
    (x : Config E) (e : E) (he : e ∈ S) :
    (∑ d ∈ S, crossSq s (scale c z) x e d) ≤ 9*budget s c B e := by
  have z0 : crossSq s (scale c z) x e e = 0 := by simp [crossSq]
  rw [← add_sum_erase S _ he,z0,zero_add]
  apply le_trans (sum_le_sum fun d hd => cross_bound w e d
    (mem_erase.mp hd).1.symm x (l.unique e he d (mem_erase.mp hd).2 (mem_erase.mp hd).1.symm) c)
  have h (d : E) : s e ∩ s d = patch s (s e) d := inter_comm _ _
  simp_rw [h]
  rw [exchange,budget,mul_sum]
  refine le_trans (b:=∑ p ∈ patch s B e, (touch s (S.erase e) p).card * (3*c p^2)) ?_ ?_
  · apply le_of_eq
    symm
    apply sum_subset (show patch s B e ⊆ s e from inter_subset_left)
    intro p hp hn
    rw [hc p (fun t => hn (mem_inter.mpr ⟨hp,t⟩))]
    ring
  apply sum_le_sum
  intro p hp
  obtain ⟨a,b⟩ := mem_inter.mp hp
  have mem : e ∈ touch s S p := mem_filter.mpr ⟨he,a⟩
  have eq : touch s (S.erase e) p = (touch s S p).erase e := by
    ext; simp [touch,and_assoc]
  rw [eq,card_erase_of_mem mem,l.four p b]; norm_num; ring_nf; exact le_rfl
end Slice.Lattice
