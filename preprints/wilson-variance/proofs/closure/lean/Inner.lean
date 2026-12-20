import Views
noncomputable section
namespace Slice.Lattice
open scoped Classical
open Finset MeasureTheory Quaternion
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
variable {E P : Type}
variable {s : E → Finset P} {z f : P → Fn E} {S : Finset E} {β : ℝ}
variable {B : Finset P} {c : P → ℝ}
def patch (s : E → Finset P) (B : Finset P) (e : E) := s e ∩ B
def opposite (s : E → Finset P) (e : E) (B : Finset P) (o : P → E) :=
  (patch s B e).image o
structure Matching (s : E → Finset P) (e : E) (B : Finset P) (o : P → E) : Prop where
  apart : ∀ d ∈ opposite s e B o, d ≠ e
  meet : ∀ p ∈ patch s B e, s (o p) ∩ s e = {p}
  split : ∀ d ∈ opposite s e B o, ∀ j ∈ opposite s e B o, d≠j → s d ∩ s j = ∅
  six : ∀ d ∈ opposite s e B o, (s d).card ≤ 6

variable {e : E} {o : P → E}
theorem Matching.inj (h : Matching s e B o) : Set.InjOn o (patch s B e) := by
  intro p hp q hq eq
  have a := h.meet p hp
  rw [eq,h.meet q hq] at a
  exact (singleton_inj.mp a).symm
theorem Matching.cap (h : Matching s e B o) : Cap s (opposite s e B o) 6 := by
  intro d hd
  rw [sum_eq_single_of_mem d hd]
  · simp only [deg,inter_self]
    exact_mod_cast h.six d hd
  intro j hj n
  simp [deg,h.split d hd j hj n.symm]

def chunk (s : E → Finset P) (c : P → ℝ) (z : P → Fn E) (e : E) (a : Ax) (p : P) :=
  if p ∈ s e then T e a (scale c z p) else 0
theorem sub_aff (w : Words s z) (h : Matching s e B o) (c : P → ℝ) (a : Ax) :
    Aff s (chunk s c z e a) (opposite s e B o) := by
  constructor
  · intro d hd p hp
    unfold chunk
    split
    · exact (((w.unit d p hp).harm.scale (c p)).other (h.apart d hd).symm a)
    exact zeroH d
  intro d hd p hp
  unfold chunk
  split
  · have u : Flat d (scale c z p) := fun x q => by simp [scale,w.flat d p hp x q]
    exact u.other (h.apart d hd).symm a
  intro x q; rfl

theorem collapse (h : Matching s e B o) (a : Ax) {p : P} (hp : p ∈ patch s B e) :
    part s (chunk s c z e a) (o p) = T e a (scale c z p) := by
  have m : p ∈ s (o p) ∩ s e := by rw [h.meet p hp]; simp
  rw [part,sum_eq_single_of_mem p (mem_inter.mp m).1,chunk,if_pos (mem_inter.mp m).2]
  intro q hq n
  have u : q ∉ s e := fun t => by
    have v := mem_inter.mpr ⟨hq,t⟩
    rw [h.meet p hp,mem_singleton] at v
    exact n v
  exact if_neg u

theorem chunkEnergy (h : Matching s e B o) (w : Words s z) (x : Config E) (c : P → ℝ) :
    (∑ a, ∑ d ∈ opposite s e B o, speed s (chunk s c z e a) x d) =
    ∑ p ∈ patch s B e, c p^2*(2+z p x^2) := by
  rw [sum_comm,opposite,sum_image h.inj]
  apply sum_congr rfl
  intro p hp
  have m : p ∈ s (o p) ∩ s e := by rw [h.meet p hp];simp
  have n := h.apart _ (mem_image_of_mem o hp)
  have k := block (w.unit e p (mem_inter.mp m).2) (w.unit (o p) p (mem_inter.mp m).1) n x
  simp only [speed,en,grad,fun a => collapse (c:=c) (z:=z) h a hp,← k]
  simp only [T,scale,ContinuousMap.coe_mk,ContinuousMap.smul_apply,smul_eq_mul,mul_pow,← mul_sum]

theorem chunkDiagonal (h : Matching s e B o) (w : Words s z) (x : Config E) (c : P → ℝ) :
    (∑ a, ∑ d ∈ opposite s e B o, 3*(part s (chunk s c z e a) d x)^2) =
    ∑ p ∈ patch s B e, 3*c p^2*(1-z p x^2) := by
  rw [sum_comm,opposite,sum_image h.inj]
  apply sum_congr rfl
  intro p hp
  have k := unit_frame (w.unit e p (mem_inter.mp hp).1) x
  simp only [fun a => collapse (c:=c) (z:=z) h a hp,← k]
  simp only [T,scale,ContinuousMap.coe_mk,ContinuousMap.smul_apply,smul_eq_mul,mul_pow,← mul_sum,mul_assoc]

variable [Fintype P]
theorem chunkSum (s : E → Finset P) (c : P → ℝ) (z : P → Fn E) (e : E) (a : Ax) :
    (∑ p, chunk s c z e a p) = grad s (scale c z) e a := by
  ext x
  simp only [chunk,← sum_filter,filter_mem_eq_inter,univ_inter,grad,T,part,
    ContinuousMap.sum_apply,ContinuousMap.coe_mk]

variable [Fintype E]
theorem stable (i : Dir S) : Invariant (base E) (direction i) := haar _ _ (axisCont i.1.val (gen i.2) (gen_r _) (gen_u _)) (axisZero ..)
theorem curve_integral (w : Words s z) (b : 0 ≤ β) (H : Aff s f S)
    (D : Aff s (pot β z) S) {l : ℝ} (cap : Cap s S l) :
    avg (base E) (∑ p, pot β z p) (jf H D).curvature ≤
      l*β*avg (base E) (∑ p, pot β z p) (jf H D).energy := by
  rw [← smul_eq_mul,← map_smul]
  apply monotoneAvg
  apply ContinuousMap.le_def.mpr
  intro x
  rw [curveView,ContinuousMap.smul_apply,smul_eq_mul,energyView]
  exact total_bill w b x (fun e a => grad s f e a x) cap
end Slice.Lattice
