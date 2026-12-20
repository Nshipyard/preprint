import Quaternion
noncomputable section
namespace Slice
open scoped Classical
open Finset
variable {Ω : Type} [TopologicalSpace Ω] {I : Type} [Fintype I]
variable {r : I → Flow Ω} {V f : Obs Ω} {B : I → Obs Ω}
theorem Along.add {s : Flow Ω} {a b c d : Obs Ω} (h : Along s a b) (k : Along s c d) :
    Along s (a+c) (b+d) := fun t x => (h t x).add (k t x)
theorem Along.constOrbit {s : Flow Ω} {a : Obs Ω}
    (h : ∀ t x, a (s.rot t x) = a x) : Along s a 0 := by
  intro t x
  simp only [h,ContinuousMap.zero_apply]
  exact hasDerivAt_const _ _
theorem Along.triple {s : Flow Ω} {a b : Obs Ω} (h : Along s a b) :
    Along s (3*a) (3*b) := by
  have t : (3:Obs Ω) = 1+1+1 := by norm_num
  rw [t,add_mul,add_mul,add_mul,add_mul,one_mul,one_mul]
  exact (h.add h).add h

/-- First harmonic data. No score or integrated identity is a field. -/
structure Local (r : I → Flow Ω) (V : Obs Ω) (B : I → Obs Ω) (f : Obs Ω) where
  g : I → Obs Ω
  u : I → Obs Ω
  t : I → Obs Ω
  h : I → I → Obs Ω
  w : I → I → Obs Ω
  j : I → I → Obs Ω
  ext : I → Finset I
  first : ∀ i, Along (r i) f (g i)
  active : ∀ i, Along (r i) (u i) (g i)
  second : ∀ i, Along (r i) (g i) (-u i)
  pot : ∀ i, Along (r i) (t i) (B i)
  off : ∀ i k, k ∈ ext i → Along (r i) (u k) (w i k) ∧
    Along (r i) (g k) (h i k) ∧ Along (r i) (B k) (j i k) ∧
    Along (r k) (g i) (h i k) ∧ Along (r k) (h i k) (-w i k)
  masked : ∀ i k, k ∉ ext i → h i k = 0 ∧ w i k = 0
  local_sum : ∀ i, (∑ k ∈ (ext i)ᶜ, u k) = 3*u i
  dot : ∀ i s x, let a := u i * t i + ∑ k ∈ (ext i)ᶜ, g k * B k
                 a ((r i).rot s x) = a x

namespace Local
open scoped Classical
variable (L : Local r V B f)
def force (i : I) := L.g i * L.t i - ∑ k ∈ L.ext i, L.g k * L.j i k

theorem derivScore (i : I) : Along (r i) (∑ k, (L.u k - L.g k*B k))
    (3*L.g i + L.u i*B i + L.force i + ∑ k, (L.w i k - L.h i k*B k)) := by
  have main := (L.active i).triple.sub
    ((Along.constOrbit (s := r i)
       (a := L.u i * L.t i + ∑ k ∈ (L.ext i)ᶜ, L.g k * B k) (L.dot i)).sub
      ((L.active i).mul (L.pot i)))
  have other : Along (r i) (∑ k ∈ L.ext i, (L.u k - L.g k*B k))
       (∑ k ∈ L.ext i, (L.w i k - (L.h i k * B k + L.g k*L.j i k))) := by
    apply Along.sum
    intro k hk
    obtain ⟨a,b,c,_⟩ := L.off i k hk
    exact a.sub (b.mul c)
  have mask : (∑ k, (L.w i k - L.h i k*B k)) =
      ∑ k ∈ L.ext i, (L.w i k - L.h i k*B k) := by
    symm
    apply sum_subset (subset_univ _)
    intro k _ hk
    obtain ⟨a,b⟩ := L.masked i k hk
    simp [a,b]
  rw [mask,← sum_add_sum_compl (L.ext i) (fun k => L.u k - L.g k * B k)]
  convert other.add main using 1
  · rw [sum_sub_distrib,sum_sub_distrib,L.local_sum]
    ring
  · unfold force
    simp only [sum_sub_distrib,sum_add_distrib]
    ring

def jet : Jet r V B f where
  g := L.g
  u := L.u
  h := L.h
  w := L.w
  C := L.force
  first := L.first
  active := L.active
  second := L.second
  mixed := by
    intro i k
    by_cases d : k ∈ L.ext i
    · exact Or.inr (L.off i k d).2.2.2
    exact Or.inl (L.masked i k d)
  scoreDiff := L.derivScore
end Local
end Slice
