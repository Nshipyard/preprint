import Lattice
noncomputable section
namespace Slice.Lattice
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open MeasureTheory Finset
open scoped Classical
variable {E P A : Type} [Fintype E] [Fintype P] [Fintype A]
theorem negL (x y : G) : (-x)*y= -(x*y) := by
  apply Subtype.ext
  change (-x.val)*y.val= -(x.val*y.val)
  ext <;> simp
theorem negR (x y : G) : x*(-y)= -(x*y) := by
  apply Subtype.ext
  change x.val*(-y.val)= -(x.val*y.val)
  ext <;> simp
def changeOne (e : E) (a : G) : Config E := fun i => if i=e then a else 1
omit [Fintype E] in
theorem wordFirst (p : Fin 4 → E) (inj : Function.Injective p) (x : Config E) (a : G) :
    word p (changeOne (p 0) a * x) = a * word p x := by
  simp [word,changeOne,inj.eq_iff,mul_assoc]
omit [Fintype E] in
theorem wordSecond (p : Fin 4 → E) (inj : Function.Injective p) (x : Config E) :
    word p (changeOne (p 1) (-1) * x) = -word p x := by
  simp [word,changeOne,inj.eq_iff,negL,negR]
omit [Fintype E] in
theorem unchanged (q : Fin 4 → E) (e : E) (miss : ∀ a, q a ≠ e)
    (x : Config E) (a : G) : word q (changeOne e a * x) = word q x := by
  simp [word,changeOne,miss]

theorem orthogonal (p q : Fin 4 → E) (inj : Function.Injective p)
    (sep : (∀ a, q a ≠ p 0) ∨ (∀ a, q a ≠ p 1)) :
    avg (base E) 0 (trace p * trace q) = 0 := by
  let f := (trace p * trace q)*weight (0 : Obs (Config E))
  obtain ⟨e,miss,n⟩ : ∃ e, (∀ a, q a ≠ e) ∧
      ∀ x, word p (changeOne e (-1)*x) = -word p x := by
    rcases sep with h|h
    · exact ⟨p 0,h,fun x => by rw [wordFirst p inj,negL,one_mul]⟩
    exact ⟨p 1,h,wordSecond p inj⟩
  have h : (fun x => f (changeOne e (-1) * x)) = fun x => - f x := by
    funext x
    simp only [f,trace,weight,ContinuousMap.mul_apply,ContinuousMap.coe_mk,n,
      unchanged q e miss,ContinuousMap.zero_apply]
    change (- ((word p x).val)).re * _ * _ = _
    simp
  have eq := integral_mul_left_eq_self (μ := base E) f (changeOne e (-1))
  rw [h,integral_neg] at eq
  change (∫ x, f x ∂base E) = 0
  linarith

theorem diagonal (p : Fin 4 → E) (inj : Function.Injective p) :
    avg (base E) 0 (trace p * trace p) = 1/4 := by
  let f := trace p * trace p
  let L := avg (base E) (0 : Obs (Config E))
  let shifted (a : G) : Obs (Config E) :=
    ⟨fun x => f (changeOne (p 0) a * x),f.continuous.comp (continuous_const.mul continuous_id)⟩
  have unit : weight (0 : Obs (Config E)) = 1 := by ext; simp [weight]
  have shift (a : G) : L (shifted a) = L f := by
    change (∫ x, (shifted a*weight (0 : Obs (Config E))) x ∂base E) = ∫ x, (f*weight (0 : Obs (Config E))) x ∂base E
    rw [unit,mul_one,mul_one]
    exact integral_mul_left_eq_self f (changeOne (p 0) a)
  let i : G := ⟨Q.i,normSq_iff _ (by norm_num [Q.ns,Q.i])⟩
  let j : G := ⟨Q.j,normSq_iff _ (by norm_num [Q.ns,Q.j])⟩
  let k : G := ⟨Q.k,normSq_iff _ (by norm_num [Q.ns,Q.k])⟩
  have one : f + shifted i + shifted j + shifted k = 1 := by
    ext x
    simp only [shifted,f,trace,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.coe_mk,
      ContinuousMap.one_apply,wordFirst p inj]
    let z := (word p x).val
    change z.re*z.re + (Q.i*z).re*(Q.i*z).re + (Q.j*z).re*(Q.j*z).re +
      (Q.k*z).re*(Q.k*z).re = 1
    have q := Q.frame z
    unfold Q.triple at q
    have e : Q.ns z = 1 := ns_one _
    linarith
  have h := congrArg L one
  have e : L 1 = 1 := by
    change (∫ x, ((1 : Obs (Config E))*weight (0 : Obs (Config E))) x ∂base E) = 1
    simp [unit]
  rw [map_add,map_add,map_add,shift,shift,shift,e] at h
  change L f = 1/4
  linarith
end Slice.Lattice
namespace Slice.Lattice
open MeasureTheory Finset
open scoped Classical
variable {E P A : Type} [Fintype E] [Fintype P] [Fintype A]
theorem uniform (faces : A → Fin 4 → E) (p : P → Fin 4 → E) (c : P → ℝ)
    (inj : ∀ i, Function.Injective (p i))
    (sep : ∀ i j, i ≠ j → (∀ a, p j a ≠ p i 0) ∨ (∀ a, p j a ≠ p i 1)) :
    wilsonLoss faces p 0 c = mass c / 8 := by
  let L := avg (base E) (0 : Obs (Config E))
  have one : L 1 = 1 := by
    have unit : weight (0 : Obs (Config E)) = 1 := by ext; simp [weight]
    change (∫ x, ((1 : Obs (Config E))*weight (0 : Obs (Config E))) x ∂base E) = 1
    simp [unit]
  have h : L (obs p c * obs p c) = mass c / 4 := by
    unfold obs mass
    rw [sum_mul,map_sum,sum_div]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,map_sum,sum_eq_single i]
    · rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      have d : L (trace (p i) * trace (p i)) = 1/4 := diagonal (p i) (inj i)
      rw [d]
      ring
    · intro j _ h
      have d : L (trace (p i) * trace (p j)) = 0 :=
        orthogonal (p i) (p j) (inj i) (sep i j (Ne.symm h))
      rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,d,smul_zero,smul_zero]
    · simp
  unfold wilsonLoss reading density
  rw [zero_smul,h,one]
  ring
end Slice.Lattice
