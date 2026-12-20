import Combine
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Slice.Lattice
open Finset
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 90000
variable {n : Fin 4 → ℕ}
abbrev Bond (n : Fin 4 → ℕ) := Sites n × Fin 4
def side (p : Face n) (i : Fin 4) : Fin 4 :=
  if p.2.val.1=i then p.2.val.2 else p.2.val.1
def pair (p : Face n) (i j : Fin 4) :=
  (p.2.val.1=i ∧ p.2.val.2=j) ∨ (p.2.val.1=j ∧ p.2.val.2=i)
def Hit (e : Bond n) (p : Face n) := ∃ k, square p k=e
variable {p q : Face n} {e d : Bond n} {i j : Fin 4} {x y : Sites n}

theorem desc (h : Hit e p) :
    pair p e.2 (side p e.2) ∧ (e.1=p.1 ∨ e.1=step p.1 (side p e.2)) := by
  obtain ⟨a,rfl⟩ := h
  rcases p with ⟨x,⟨⟨i,j⟩,h⟩⟩
  have h' : i≠j := ne_of_lt h
  fin_cases a <;> simp [square,side,pair,h']

theorem mkHit (h : pair p i j) (u : x=p.1 ∨ x=step p.1 j) : Hit (x,i) p := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases u with rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨3,rfl⟩

theorem side_ne (h : Hit e p) : e.2 ≠ side p e.2 := by
  have l := p.2.property
  rcases (desc h).1 with ⟨a,b⟩|⟨a,b⟩ <;> omega

theorem from_pair (h : pair p i j) (g : pair q i j) (z : p.1=q.1) : p=q := by
  have l := p.2.property
  have l' := q.2.property
  unfold pair at h g
  exact Prod.ext z (Subtype.ext (Prod.ext (by omega) (by omega)))

theorem side_axis (h : Hit e p) (g : Hit d p) (ne : d.2≠e.2) : side p e.2 = d.2 := by
  have a := (desc h).1
  have b := (desc g).1
  unfold pair at a b
  omega
theorem step_inj (h : step x i = step y i) : x=y := by
  funext j
  have eq := congrFun h j
  by_cases a : i=j <;> simpa [step,a] using eq
theorem two (size : ∀ i, 4 ≤ n i) (i : Fin 4) (x : Sites n) : step (step x i) i ≠ x := by
  intro h
  have a := congrFun h i
  simp only [step,if_true] at a
  have t : ((2:ℕ) : ZMod (n i))=0 := by
    apply add_left_cancel (a:=x i)
    norm_num
    linear_combination a
  have d := (ZMod.natCast_eq_zero_iff _ _).mp t
  have r := Nat.le_of_dvd (by decide : 0 < 2) d
  exact (by have := size i; omega)
theorem three (size : ∀ i, 4 ≤ n i) (i : Fin 4) (x : Sites n) :
    step (step (step x i) i) i ≠ x := by
  intro h
  have a := congrFun h i
  simp only [step,if_true] at a
  have t : ((3:ℕ) : ZMod (n i))=0 := by
    apply add_left_cancel (a:=x i)
    norm_num
    linear_combination a
  have d := (ZMod.natCast_eq_zero_iff _ _).mp t
  have r := Nat.le_of_dvd (by decide : 0 < 3) d
  exact (by have := size i; omega)

def Jump (x y : Sites n) (i : Fin 4) := y=step x i ∨ x=step y i
theorem fixed (h : Jump x y i) (ne : i≠j) : x j=y j := by
  rcases h with rfl|rfl <;> simp [step,ne]
theorem changeAt (size : ∀ i, 4 ≤ n i) (h : Jump x y i) : x i ≠ y i := by
  haveI : Fact (1 < n i) := ⟨by linarith [size i]⟩
  rcases h with rfl|rfl <;> simp [step]
theorem jump_dir (size : ∀ i, 4 ≤ n i) (h : Jump x y i) (k : Jump x y j) : i=j :=
  Classical.byContradiction fun n => changeAt size h (fixed k (Ne.symm n))
theorem parallel (h : Hit e p) (g : Hit d p) (ne : e≠d) (eq : e.2=d.2) :
    Jump e.1 d.1 (side p e.2) := by
  have a := (desc h).2
  have b := (desc g).2
  rw [← eq] at b
  have n : e.1 ≠ d.1 := fun he => ne (Prod.ext he eq)
  rcases a with a|a <;> rcases b with b|b <;> simp [Jump,a,b] at *

theorem unique_pair (size : ∀ i, 4 ≤ n i) (a : Hit e p) (b : Hit d p)
    (c : Hit e q) (g : Hit d q) (ne : e≠d) : p=q := by
  have h := desc a
  have k := desc c
  by_cases eq : e.2=d.2
  · have r := jump_dir size (parallel a b ne eq) (parallel c g ne eq)
    rw [← r] at k
    refine from_pair h.1 k.1 ?_
    have u := (desc b).2
    have v := (desc g).2
    rw [← eq] at u
    rw [← eq,← r] at v
    have neq : e.1 ≠ d.1 := fun z => ne (Prod.ext z eq)
    rcases h.2 with H|H <;> rcases k.2 with K|K
    · exact H.symm.trans K
    · rw [H] at neq
      rw [H] at K
      have D := u.resolve_left (Ne.symm neq)
      have W := v.resolve_right (by rw [← K]; exact Ne.symm neq)
      exact (two size (side p e.2) q.1 (by rw [← K,← D,W])).elim
    · rw [K] at neq
      rw [K] at H
      have D := v.resolve_left (Ne.symm neq)
      have W := u.resolve_right (by rw [← H]; exact Ne.symm neq)
      exact (two size (side p e.2) p.1 (by rw [← H,← D,W])).elim
    exact step_inj (H.symm.trans K)
  rw [side_axis a b (Ne.symm eq)] at h
  rw [side_axis c g (Ne.symm eq)] at k
  have u := (desc b).2
  have v := (desc g).2
  rw [side_axis b a eq] at u
  rw [side_axis g c eq] at v
  refine from_pair h.1 k.1 ?_
  funext l
  by_cases t : d.2=l
  · have s : e.2≠l := t ▸ eq
    rcases u with u|u <;> rcases v with v|v <;>
      simpa [step,s] using congrFun (u.symm.trans v) l
  rcases h.2 with u|u <;> rcases k.2 with v|v <;>
    simpa [step,t] using congrFun (u.symm.trans v) l
end Slice.Lattice
