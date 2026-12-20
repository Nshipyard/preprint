import ComplexCase
noncomputable section
namespace Slice.Lattice
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 90000
variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]

def gauge (u : Sites n → G) (x : Config (Bond n)) : Config (Bond n) :=
  fun e => u e.1 * x e * (u (step e.1 e.2))⁻¹

omit [∀ i, NeZero (n i)] in
theorem gaugeLoop (p : Face n) (u : Sites n → G) (x : Config (Bond n)) :
    trace (loopFace p) (gauge u x) = trace (loopFace p) x := by
  have h : step (step p.1 p.2.val.1) p.2.val.2 = step (step p.1 p.2.val.2) p.2.val.1 := by
    funext i
    unfold step
    split_ifs <;> rfl
  have t : word (loopFace p) (gauge u x) = u p.1 * word (loopFace p) x * (u p.1)⁻¹ := by
    rw [boundary,boundary]
    simp only [gauge,h,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
  change (word _ _).val.re = (word _ _).val.re
  rw [t,show ∀ a b : G, (a*b).val.re = (b*a).val.re from fun a b => Q.cycle a.val b.val,
    inv_mul_cancel_left]

theorem readingDifference (c : Face n → ℂ) (k : ZMod (n 3)) (x : Config (Bond n)) :
    diff c k x = ∑ p, c p * ((trace (loopFace p) x : ℂ) -
      (trace (loopFace ((timeShift n k).symm p)) x : ℂ)) := by
  simp only [diff,sub_mul,mul_sub,sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp (timeShift n k) (fun p =>
    c p * (trace (loopFace ((timeShift n k).symm p)) x : ℂ))]
  simp

theorem zeroReal (size : ∀ i, 4 ≤ n i) (c : Face n → ℝ) (hc : Supported c)
    (k : ZMod (n 3)) (hk : k≠0) :
    wilsonLoss (loopFace (n:=n)) loopFace 0 (delta c k) = mass c / 4 := by
  have inj (p : Face n) : Function.Injective (loopFace p) :=
    (noRepeat size p).comp orderFace.injective
  have sep (p q : Face n) (h : p≠q) :
      (∀ a, loopFace q a ≠ loopFace p 0) ∨ (∀ a, loopFace q a ≠ loopFace p 1) := by
    by_contra! bad
    obtain ⟨⟨a,s⟩,⟨b,t⟩⟩ := bad
    exact h (unique_pair (e:=loopFace p 0) (d:=loopFace p 1) size
      ⟨orderFace 0,rfl⟩ ⟨orderFace 1,rfl⟩ ⟨orderFace a,s⟩ ⟨orderFace b,t⟩
      (fun eq => zero_ne_one (inj p eq)))
  rw [uniform _ _ _ inj sep,doubled c k hk (fun p hp => (hc p hp).2)]
  ring

theorem zeroWilson (size : ∀ i, 4 ≤ n i) (c : Face n → ℂ) (hc : SupportedC c)
    (k : ZMod (n 3)) (hk : k≠0) : twoSlice c k 0 = cmass c / 4 := by
  have r := zeroReal size (fun p => (c p).re)
    (fun p hp => hc p (by intro he; simp [he] at hp)) k hk
  have t := zeroReal size (fun p => (c p).im)
    (fun p hp => hc p (by intro he; simp [he] at hp)) k hk
  simp only [twoSlice,splitPower,map_add,splitMass,add_div]
  exact congrArg₂ (· + ·) r t
end Slice.Lattice
