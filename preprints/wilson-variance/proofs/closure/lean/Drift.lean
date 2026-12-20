import Family
import Contraction
noncomputable section
namespace Slice.Lattice
open scoped Classical
open Finset MeasureTheory Quaternion
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
variable {E P : Type}
variable {s : E → Finset P} {z f : P → Fn E} {S : Finset E} {β : ℝ}
def scale (c : P → ℝ) (z : P → Fn E) (p : P) := c p • z p
def pot (β : ℝ) (z : P → Fn E) := scale (fun _ => β) z
def deg (s : E → Finset P) (e d : E) : ℝ := ↑(s e ∩ s d).card
def speed (s : E → Finset P) (f : P → Fn E) (x : Config E) (e : E) :=
  en (fun a => grad s f e a x)
theorem enn (v : Ax → ℝ) : 0 ≤ en v := sum_nonneg fun _ _ => sq_nonneg _
def bill (s : E → Finset P) (v : P → Fn E) (x : Config E)
    (u : E → Ax → ℝ) (e d : E) : ℝ :=
  if e=d then en (u e) * part s v e x
  else -(∑ a, ∑ b, u e a * u d b * mix s v e a d b x)
structure Words (s : E → Finset P) (z : P → Fn E) : Prop where
  unit : ∀ e p, p ∈ s e → UnitH e (z p)
  flat : ∀ e p, p ∉ s e → Flat e (z p)
theorem Words.aff (w : Words s z) (c : P → ℝ) (S : Finset E) :
    Aff s (scale c z) S where
  lin e _ p h := (w.unit e p h).harm.scale _
  rest e _ p h x q := by simp [scale,w.flat e p h x q]
theorem bill_bound (w : Words s z) (hb : 0 ≤ β) (x : Config E) (u : E → Ax → ℝ) (e d : E) :
    bill s (pot β z) x u e d ≤ β * deg s e d * (en (u e)+en (u d))/2 := by
  unfold bill
  split
  next eq =>
    subst d
    have h : part s (pot β z) e x ≤ (s e).card * β := by
      simp only [part,pot,scale,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
      apply le_trans (b := ∑ _p ∈ s e, β)
      · apply sum_le_sum
        intro p hp
        exact mul_le_of_le_one_right hb (by nlinarith [(w.unit e p hp).sq x])
      simp
    simp only [deg,inter_self]
    nlinarith only [mul_le_mul_of_nonneg_left h (enn (u e))]
  next ne =>
    let F := s e ∩ s d
    have eq (a b : Ax) : mix s (pot β z) e a d b x =
        ∑ p ∈ F, β * T d b (T e a (z p)) x := by
      simp only [mix,T,both,ContinuousMap.coe_mk,ContinuousMap.sum_apply,pot,scale,
        ContinuousMap.smul_apply,smul_eq_mul,F]
    simp_rw [eq,mul_sum]
    conv_lhs =>
      arg 1
      arg 2
      ext a
      rw [sum_comm]
    rw [sum_comm,← sum_neg_distrib]
    have h (p : P) (hp : p ∈ F) := mix_bound (w.unit e p (mem_inter.mp hp).1)
      (w.unit d p (mem_inter.mp hp).2) ne x (u e) (u d)
    apply le_trans (b:= ∑ _p ∈ F, β*((en (u e)+en (u d))/2))
    · refine sum_le_sum fun p hp => ?_
      convert mul_le_mul_of_nonneg_left (h p hp) hb using 1
      rw [mul_neg]
      simp only [mul_sum]
      congr 1
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [sum_const,nsmul_eq_mul]
    change (F.card : ℝ)*_ ≤ β*(F.card : ℝ)*_/2
    exact le_of_eq (by ring)

def Cap (s : E → Finset P) (S : Finset E) (l : ℝ) :=
  ∀ e ∈ S, (∑ d ∈ S, deg s e d) ≤ l
theorem total_bill (w : Words s z) (hb : 0 ≤ β) (x : Config E) (u : E → Ax → ℝ)
    {l : ℝ} (cap : Cap s S l) :
    (∑ e ∈ S, ∑ d ∈ S, bill s (pot β z) x u e d) ≤ l * β * ∑ e ∈ S, en (u e) := by
  apply le_trans (sum_le_sum fun e _ => sum_le_sum fun d _ => bill_bound w hb x u e d)
  have sym : (∑ e ∈ S, ∑ d ∈ S, β * deg s e d * en (u d)) =
      ∑ e ∈ S, ∑ d ∈ S, β * deg s e d * en (u e) := by
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun d _ => by rw [deg,inter_comm,deg]
  simp only [mul_add,← sum_div,sum_add_distrib]
  rw [sym,show ∀ a : ℝ, (a+a)/2=a by intro a; ring,mul_sum]
  apply sum_le_sum
  intro e he
  rw [← sum_mul,← mul_sum,mul_comm l]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cap e he) hb) (enn _)
end Slice.Lattice
