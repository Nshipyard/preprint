import Torus
noncomputable section
namespace Slice.Lattice
open scoped Classical
open Quaternion Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 95000
variable {E : Type}
abbrev Ax := Fin 3
def gen : Ax → Q.H := ![Q.i,Q.j,Q.k]
theorem gen_sq (a : Ax) : gen a * gen a = -1 := by
  fin_cases a <;> ext <;> norm_num [gen,Q.i,Q.j,Q.k]
theorem gen_u (a : Ax) : Q.ns (gen a) = 1 := by
  fin_cases a <;> norm_num [gen,Q.ns,Q.i,Q.j,Q.k]
theorem gen_r (a : Ax) : (gen a).re = 0 := by fin_cases a <;> rfl
def basisG (a : Ax) : G := ⟨gen a,normSq_iff _ (gen_u a)⟩
def flow (e : E) (a : Ax) : Flow (Config E) :=
  turn _ (axisCont e (gen a) (gen_r a) (gen_u a)) (axisZero ..)
def move (e : E) (q : G) (x : Config E) := changeOne e q * x
abbrev Fn (E : Type) := Obs (Config E)
def T (e : E) (a : Ax) (f : Fn E) : Fn E :=
  ⟨fun x => f (move e (basisG a) x), f.continuous.comp (continuous_const.mul continuous_id)⟩
def Harm (e : E) (f : Fn E) := ∀ x, ∃ w : Q.H, ∀ q : G,
  f (move e q x) = (q.val*w).re
def Flat (e : E) (f : Fn E) := ∀ x q, f (move e q x) = f x
theorem move_mul (e : E) (q r : G) (x : Config E) :
    move e q (move e r x) = move e (q*r) x := by
  funext j
  by_cases h : j=e <;> simp [move,changeOne,h,mul_assoc]
theorem move_one (e : E) (x : Config E) : move e 1 x=x := by
  funext j; simp [move,changeOne]
theorem moves {e d : E} (h : e≠d) (q r : G) (x : Config E) :
    move e q (move d r x) = move d r (move e q x) := by
  funext j
  by_cases a : j=e
  · simp [move,changeOne,a,h]
  simp [move,changeOne,a]
variable {e d : E} {f g : Fn E}
theorem Harm.atOne (x : Config E) (w : Q.H) (u : ∀ q : G, f (move e q x)=(q.val*w).re) :
    f x = w.re := by
  have h := u 1
  rw [move_one] at h
  change f x = ((1 : Q.H)*w).re at h
  rwa [one_mul] at h
theorem Harm.fst (h : Harm e f) (a : Ax) :
    Along (flow e a) f (T e a f) := by
  intro t x
  obtain ⟨w,hw⟩ := h x
  let q := rotate (gen a) (gen_r a) (gen_u a)
  change HasDerivAt (fun s => f (move e (q s) x))
    (f (move e (basisG a) (move e (q t) x))) t
  simp only [move_mul,hw]
  change HasDerivAt (fun s => (Q.spin (gen a) s*w).re) ((gen a*Q.spin (gen a) t*w).re) t
  rw [mul_assoc]
  exact Q.deriv _ _ (gen_sq a) _
theorem Harm.snd (h : Harm e f) (a : Ax) :
    Along (flow e a) (T e a f) (-f) := by
  intro t x
  obtain ⟨w,hw⟩ := h x
  let q := rotate (gen a) (gen_r a) (gen_u a)
  change HasDerivAt (fun s => f (move e (basisG a) (move e (q s) x)))
    (-f (move e (q t) x)) t
  simp only [move_mul,hw]
  change HasDerivAt (fun s => (gen a*Q.spin (gen a) s*w).re) (-(Q.spin (gen a) t*w).re) t
  have comm (s : ℝ) : gen a * Q.spin (gen a) s = Q.spin (gen a) s * gen a := by
    unfold Q.spin
    ext <;> simp <;> ring
  simp only [comm,mul_assoc]
  have z := Q.deriv (gen a) (gen a*w) (gen_sq a) t
  rw [← mul_assoc,comm, mul_assoc (Q.spin _ _), ← mul_assoc (gen a) (gen a), gen_sq] at z
  have m : (-1 : Q.H)*w = -w := by ext <;> simp
  rw [m,mul_neg,Quaternion.re_neg] at z
  exact z
theorem Flat.der (h : Flat e f) (a : Ax) : Along (flow e a) f 0 :=
  Along.constOrbit (fun s x => h x (rotate _ _ _ s))
theorem Harm.other (h : Harm e f) (hd : d≠e) (a : Ax) : Harm e (T d a f) := by
  intro x
  obtain ⟨w,hw⟩ := h (move d (basisG a) x)
  exact ⟨w,fun q => by change f (move d _ _) = _; rw [moves hd,hw]⟩
theorem Flat.other (h : Flat e f) (hd : d≠e) (a : Ax) : Flat e (T d a f) := by
  intro x q
  change f (move d (basisG a) (move e q x)) = _
  rw [moves hd,h]
  rfl
theorem T_comm (hd : d≠e) (a b : Ax) : T d a (T e b f) = T e b (T d a f) := by
  ext x
  exact congrArg f (moves hd.symm (basisG b) (basisG a) x)
end Slice.Lattice
