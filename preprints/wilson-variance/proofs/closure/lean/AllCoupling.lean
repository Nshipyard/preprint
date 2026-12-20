import Incidence
noncomputable section
namespace Slice.Lattice
open Finset
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 90000
variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]
-- square is an enumeration for incidence only. Order the boundary before multiplication.
def orderFace : Equiv.Perm (Fin 4) := Equiv.swap 1 3
def loopFace (p : Face n) := square p ∘ orderFace

omit [∀ i, NeZero (n i)] in
theorem boundary (p : Face n) (x : Config (Bond n)) :
    word (loopFace p) x =
    x (p.1,p.2.val.1) * x (step p.1 p.2.val.1,p.2.val.2) *
    (x (step p.1 p.2.val.2,p.2.val.1))⁻¹ * (x (p.1,p.2.val.2))⁻¹ := by
  rfl

theorem torusWords (size : ∀ i, 4 ≤ n i) :
    Words (incidence (n:=n)) (fun p => trace (loopFace p)) := by
  constructor
  · intro e p hp
    obtain ⟨j,rfl⟩ := member.mp hp
    have h := unitWord (loopFace p) ((noRepeat size p).comp orderFace.injective)
        (orderFace.symm j)
    simpa only [loopFace,Function.comp_apply,Equiv.apply_symm_apply] using h
  intro e p hp x q
  have miss : ∀ a, loopFace p a ≠ e := fun a h => hp (member.mpr ⟨orderFace a,h⟩)
  exact congrArg (fun u : G => u.val.re) (unchanged (loopFace p) e miss x q)

def Supported (c : Face n → ℝ) := ∀ p, c p ≠ 0 → p.2.val.2 ≠ 3 ∧ p.1 3 = 0

theorem delta_support (c : Face n → ℝ) (k : ZMod (n 3)) (hc : Supported c) :
    OnSet (delta c k) (spatial n k) := by
  intro p hp
  have h : c p = 0 := by
    by_contra a
    exact hp (spa.mpr ⟨(hc p a).1,Or.inl (hc p a).2⟩)
  have j : c (timeShift n k p)=0 := by
    by_contra a
    obtain ⟨u,v⟩ := hc _ a
    change p.1 3 + (Pi.single (3:Fin 4) k : Sites n) 3 = 0 at v
    exact hp (spa.mpr ⟨u,Or.inr (by simpa using v)⟩)
  simp [delta,h,j]
theorem allCoupling (size : ∀ i, 4 ≤ n i) (c : Face n → ℝ) (hc : Supported c)
    (k : ZMod (n 3)) (hk : k≠0) (b : ℝ) (hb : 0≤b) :
    8*mass c/((4+6*b)*(44+83*b)) ≤ wilsonLoss (loopFace (n:=n)) loopFace b (delta c k) ∧
    8*mass c/((7/2+6*b)*(143/4+82*b)) ≤ wilsonLoss (loopFace (n:=n)) loopFace b (delta c k) := by
  have h := combined (torusLayout size k) (torusWords size) (delta_support c k hc) hb
     (mass c) (doubled c k hk (fun p hp => (hc p hp).2))
  have eq : (∑ p : Face n, pot b (fun q => trace (loopFace q)) p) =
          density (loopFace (n:=n)) b := by
    simp only [density,Finset.smul_sum,pot,scale]
  rw [eq] at h
  exact h
end Slice.Lattice
