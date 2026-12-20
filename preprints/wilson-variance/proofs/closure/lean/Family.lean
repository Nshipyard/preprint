import Frame
noncomputable section
namespace Slice.Lattice
open scoped Classical
open Finset MeasureTheory Quaternion
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
variable {E P : Type}

abbrev Dir (S : Finset E) := S × Ax
variable {S : Finset E} {s : E → Finset P} {z v : P → Fn E}
def part (s : E → Finset P) (z : P → Fn E) (e : E) := ∑ p ∈ s e, z p
def grad (s : E → Finset P) (z : P → Fn E) (e : E) (a : Ax) :=
  T e a (part s z e)
def both (s : E → Finset P) (z : P → Fn E) (e d : E) :=
  ∑ p ∈ s e ∩ s d, z p
def mix (s : E → Finset P) (z : P → Fn E) (e : E) (a : Ax) (d : E) (b : Ax) :=
  T d b (T e a (both s z e d))
def direction (i : Dir S) := flow i.1.val i.2
def vel (s : E → Finset P) (z : P → Fn E) (S : Finset E) (i : Dir S) :=
  grad s z i.1.val i.2
structure Aff (s : E → Finset P) (z : P → Fn E) (S : Finset E) : Prop where
  lin : ∀ e ∈ S, ∀ p ∈ s e, Harm e (z p)
  rest : ∀ e ∈ S, ∀ p ∉ s e, Flat e (z p)

theorem hsum (e : E) (u : Finset P) (h : ∀ p ∈ u, Harm e (z p)) :
    Harm e (∑ p ∈ u, z p) := by
  induction u using Finset.induction_on with
  | empty => rw [sum_empty]; exact zeroH e
  | @insert p t hp ih =>
    rw [sum_insert hp]; exact (h _ (mem_insert_self _ _)).add (ih fun q hq => h q (mem_insert_of_mem hq))
theorem Aff.linPart (H : Aff s z S) {e : E} (he : e ∈ S) : Harm e (part s z e) :=
  hsum _ _ (H.lin e he)
theorem Aff.linBoth (H : Aff s z S) {e : E} (he : e ∈ S) (d : E) : Harm e (both s z e d) :=
  hsum _ _ fun p hp => H.lin e he p (mem_inter.mp hp).1
theorem Aff.derSum (H : Aff s z S) {e : E} (he : e ∈ S) (a : Ax) (u : Finset P) :
    Along (flow e a) (∑ p ∈ u, z p) (T e a (∑ p ∈ s e ∩ u, z p)) := by
  have h := (hsum (z:=z) e (s e ∩ u) fun p hp => H.lin e he p (mem_inter.mp hp).1).fst a
  have b : Flat e (∑ p ∈ u \ (s e ∩ u), z p) := by
    intro x q
    simp only [ContinuousMap.sum_apply]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    exact H.rest e he p (fun t => h2 (mem_inter.mpr ⟨t,h1⟩)) x q
  have d := (b.der a).add h
  rwa [zero_add,sum_sdiff (inter_subset_right (s₁:=s e) (s₂:=u))] at d
theorem Aff.first [Fintype P] (H : Aff s z S) (i : Dir S) :
    Along (direction i) (∑ p, z p) (vel s z S i) := by
  have a := H.derSum i.1.property i.2 univ
  rw [inter_univ] at a
  exact a
theorem transAlong {e d : E} {f g : Fn E} {a : Ax} (hd : d≠e)
    (h : Along (flow e a) f g) (b : Ax) : Along (flow e a) (T d b f) (T d b g) := by
  intro t x
  let q := rotate (gen a) (gen_r a) (gen_u a)
  change HasDerivAt (fun u => f (move d (basisG b) (move e (q u) x)))
    (g (move d (basisG b) (move e (q t) x))) t
  simp only [moves hd]
  exact h t (move d (basisG b) x)
theorem Aff.out (H : Aff s z S) {e d : E} (he : e ∈ S) (hd : d≠e) (a b : Ax) :
    Along (flow e a) (grad s z d b) (mix s z e a d b) :=
  transAlong hd (H.derSum he a (s d)) b
theorem Aff.backward (H : Aff s z S) {e d : E} (hd : d ∈ S) (hne : e≠d) (a b : Ax) :
    Along (flow d b) (grad s z e a) (mix s z e a d b) ∧
    Along (flow d b) (mix s z e a d b) (-(T e a (both s z e d))) := by
  have l : Harm d (both s z e d) := hsum _ _ fun p hp => H.lin d hd p (mem_inter.mp hp).2
  refine ⟨?_, (l.other hne a).snd b⟩
  have t := H.out hd hne b a
  unfold mix both at t
  rw [inter_comm (s d), T_comm hne] at t
  exact t
def far (i : Dir S) := univ.filter (fun j : Dir S => j.1 ≠ i.1)
theorem sum_near [DecidableEq (Dir S)] (i : Dir S) (f : Dir S → Fn E) :
    (∑ j ∈ (far i)ᶜ, f j) = ∑ a, f (i.1,a) := by
  have h : (far i)ᶜ = univ.filter (fun j : Dir S => j.1 = i.1) := by ext; simp [far]
  rw [h,sum_filter,Fintype.sum_prod_type,sum_comm]
  simp
def field [Fintype P] (H : Aff s z S) (D : Aff s v S) :
    Local (direction (S:=S)) (∑ p, v p) (vel s v S) (∑ p, z p) where
  g := vel s z S
  u i := part s z i.1.val
  t i := part s v i.1.val
  ext := far
  h i j := if i.1 = j.1 then 0 else mix s z i.1.val i.2 j.1.val j.2
  w i j := if i.1 = j.1 then 0 else T i.1.val i.2 (both s z i.1.val j.1.val)
  j i j := mix s v i.1.val i.2 j.1.val j.2
  first := H.first
  active i := (H.linPart i.1.property).fst _
  second i := (H.linPart i.1.property).snd _
  pot i := (D.linPart i.1.property).fst _
  off := by
    intro i j hj
    have hj' : j.1 ≠ i.1 := (mem_filter.mp hj).2
    have t : j.1.val ≠ i.1.val := fun h => hj' (Subtype.ext h)
    simp only [if_neg (Ne.symm hj')]
    exact ⟨H.derSum i.1.property _ (s j.1.val),H.out i.1.property t _ _,
      D.out i.1.property t _ _,H.backward j.1.property t.symm _ _⟩
  masked := by
    intro i j h
    have e : i.1 = j.1 := by by_contra n; exact h (mem_filter.mpr ⟨mem_univ _, Ne.symm n⟩)
    simp [e]
  local_sum := by
    intro i
    erw [@sum_near E S (Classical.typeDecidableEq _) i (fun k => part s z k.1.val)]
    simp [nsmul_eq_mul]
  dot := by
    intro i t x
    dsimp only; erw [@sum_near E S (Classical.typeDecidableEq _) i (fun k => vel s z S k * vel s v S k)]
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.sum_apply]
    exact axes_dot (H.linPart i.1.property) (D.linPart i.1.property)
      (rotate (gen i.2) (gen_r _) (gen_u _) t) x
end Slice.Lattice
