import Window
import Mathlib.Data.ZMod.Basic
noncomputable section
namespace Slice.Lattice
open Finset
abbrev Sites (n : Fin 4 → ℕ) := ∀ i, ZMod (n i)
abbrev Face (n : Fin 4 → ℕ) := Sites n × {ij : Fin 4 × Fin 4 // ij.1 < ij.2}
variable {n : Fin 4 → ℕ}

def step (x : Sites n) (i : Fin 4) : Sites n := fun j => if i=j then x j + 1 else x j
theorem moved (size : ∀ i, 4 ≤ n i) (x : Sites n) (i : Fin 4) : step x i ≠ x := by
  intro h
  have e := congrFun h i
  simp only [step,if_true] at e
  haveI : Fact (1 < n i) := ⟨by linarith [size i]⟩
  have h0 : (1 : ZMod (n i)) = 0 := add_left_cancel (e.trans (add_zero _).symm)
  exact one_ne_zero h0

theorem separate (size : ∀ i, 4 ≤ n i) (x : Sites n) (i j : Fin 4) (ij : i ≠ j) :
    step x i ≠ step x j := by
  intro h
  have e := congrFun h i
  simp only [step,if_true,if_neg (Ne.symm ij)] at e
  haveI : Fact (1 < n i) := ⟨by linarith [size i]⟩
  have h0 : (1 : ZMod (n i)) = 0 := add_left_cancel (e.trans (add_zero _).symm)
  exact one_ne_zero h0

-- Incidence enumeration. Wilson multiplication uses loopFace in AllCoupling. -/
def square (p : Face n) : Fin 4 → Sites n × Fin 4 :=
  let i := p.2.val.1
  let j := p.2.val.2
  ![(p.1,i),(p.1,j),(step p.1 j,i),(step p.1 i,j)]

theorem noRepeat (size : ∀ i, 4 ≤ n i) (p : Face n) : Function.Injective (square p) := by
  rcases p with ⟨x,⟨⟨i,j⟩,h⟩⟩
  have hi : i ≠ j := ne_of_lt h
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [square,hi,Ne.symm hi,moved size,Ne.symm (moved size x i),Ne.symm (moved size x j)]

theorem coord (p : Face n) (a : Fin 4) :
    (square p a).2 = p.2.val.1 ∨ (square p a).2 = p.2.val.2 := by
  fin_cases a <;> simp [square]

theorem origin (size : ∀ i, 4 ≤ n i) (q : Face n) (a b : Fin 4) (hne : a ≠ b)
    (same : (square q a).1 = (square q b).1) : (square q a).1 = q.1 := by
  rcases q with ⟨x,⟨⟨i,j⟩,h⟩⟩
  have hi : i ≠ j := ne_of_lt h
  fin_cases a <;> fin_cases b <;>
    simp [square,moved size,Ne.symm (moved size x i),Ne.symm (moved size x j),
          separate size x i j hi,separate size x j i (Ne.symm hi)] at *

theorem uniqueFace (size : ∀ i, 4 ≤ n i) (p q : Face n) (ne : p ≠ q) :
    (∀ a, square q a ≠ square p 0) ∨ (∀ a, square q a ≠ square p 1) := by
  by_contra! H
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := H
  have nab : a ≠ b := by
    intro eq
    rw [eq,hb] at ha
    exact one_ne_zero (noRepeat size p ha)
  have hq := origin size q a b nab (by rw [ha,hb]; rfl)
  rw [ha] at hq
  have u := coord q a
  have v := coord q b
  rw [ha] at u
  rw [hb] at v
  change p.2.val.1 = q.2.val.1 ∨ p.2.val.1 = q.2.val.2 at u
  change p.2.val.2 = q.2.val.1 ∨ p.2.val.2 = q.2.val.2 at v
  apply ne
  refine Prod.ext hq (Subtype.ext (Prod.ext ?_ ?_)) <;>
    have hp := p.2.property <;> have hq' := q.2.property <;> omega

end Slice.Lattice
namespace Slice.Lattice
open Finset
variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]
def timeShift (n : Fin 4 → ℕ) (k : ZMod (n 3)) : Face n ≃ Face n :=
    Equiv.prodCongr (Equiv.addRight (Pi.single (3:Fin 4) k)) (Equiv.refl _)

def delta (c : Face n → ℝ) (k : ZMod (n 3)) : Face n → ℝ :=
  fun p => c p - c (timeShift n k p)

theorem doubled (c : Face n → ℝ) (k : ZMod (n 3)) (hk : k ≠ 0)
    (atZero : ∀ p, c p ≠ 0 → p.1 3 = 0) :
    mass (delta c k) = 2*mass c := by
  have z (p : Face n) : (delta c k p)^2 = c p^2 + c (timeShift n k p)^2 := by
    unfold delta
    by_cases h : c p=0
    · rw [h]; ring
    have j : c (timeShift n k p)=0 := by
      by_contra hh
      have a := atZero _ hh
      change p.1 3 + (Pi.single (3:Fin 4) k : Sites n) 3 = 0 at a
      simp [atZero p h,hk] at a
    rw [j]; ring
  unfold mass
  simp only [z, sum_add_distrib]
  rw [Equiv.sum_comp (timeShift n k) (fun p => c p^2)]
  ring

-- An auxiliary word test, without perimeter ordering. -/
theorem unorderedWindow (size : ∀ i, 4 ≤ n i) (c : Face n → ℝ)
    (k : ZMod (n 3)) (hk : k ≠ 0)
    (atZero : ∀ p, c p ≠ 0 → p.1 3 = 0)
    (b : ℝ) (hb : 0 ≤ b) (small : b*Fintype.card (Face n) ≤ 3/8) :
    8*mass c/((4+6*b)*(44+83*b)) ≤
      wilsonLoss (square (n:=n)) square b (delta c k) :=
  window _ _ _ _ _ hb (noRepeat size) (uniqueFace size) (doubled c k hk atZero) small

-- An auxiliary word test, without perimeter ordering. -/
theorem unorderedHaar (size : ∀ i, 4 ≤ n i) (c : Face n → ℝ)
    (k : ZMod (n 3)) (hk : k ≠ 0)
    (atZero : ∀ p, c p ≠ 0 → p.1 3 = 0) :
    wilsonLoss (square (n:=n)) square 0 (delta c k) = mass c / 4 := by
  rw [uniform _ _ _ (noRepeat size) (uniqueFace size),doubled c k hk atZero]
  ring
end Slice.Lattice
