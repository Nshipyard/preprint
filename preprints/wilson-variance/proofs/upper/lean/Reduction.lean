import Layers
noncomputable section
namespace Slice.Lattice
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]
theorem threeCost (b : ℝ) (x y z : W n) :
    pairV b (x+y+z) (x+y+z) ≤ 3*(pairV b x x + pairV b y y + pairV b z z) := by
  have h : law n b ((x+y+z)*(x+y+z)) ≤ law n b ((3:ℝ) • (x*x+y*y+z*z)) := by
    apply monotoneAvg
    apply ContinuousMap.le_def.mpr
    intro a
    simp only [ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    nlinarith [sq_nonneg (x a-y a),sq_nonneg (x a-z a),sq_nonneg (y a-z a)]
  rw [map_smul,map_add,map_add,smul_eq_mul] at h
  unfold pairV
  rw [← add_div,← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (partition _ _).le

def OnePlane (c : Face n → ℝ) :=
  Supported c ∧ ∀ p q, p.2=q.2 → p.1 3=0 → q.1 3=0 → c p=c q
def seed (n : Fin 4 → ℕ) [∀ i, NeZero (n i)] (b : ℝ) (x : W n) (m : ℝ) :=
  ∃ c : Face n → ℝ, OnePlane c ∧ x=cen b (obs loopFace c) ∧ m=mass c
def extend (A : Type) [Fintype A] (b : ℝ) (P : W n → ℝ → Prop) (x : W n) (m : ℝ) :=
  ∃ (f : A → A → W n) (a : A → ℝ), Mirror b f ∧ ReflectionSym b f ∧
    StationaryRows b f ∧ x=(∑ i, f i i) ∧ m=(∑ i,a i) ∧
    ∀ i, P (∑ j, f i j) (Fintype.card A * a i)
def Good (b C : ℝ) (P : W n → ℝ → Prop) :=
  ∀ x m, P x m → pairV b x x ≤ C*m

theorem seedGood (b C : ℝ) (h : ∀ c : Face n → ℝ, OnePlane c → single b c ≤ C*mass c) :
    Good b C (seed n b) := by
  rintro _ _ ⟨c,hc,rfl,rfl⟩
  exact h c hc

theorem extendGood (A : Type) [Fintype A] [Nonempty A] {b C : ℝ} {P : W n → ℝ → Prop}
    (h : Good b C P) : Good b C (extend A b P) := by
  rintro _ _ ⟨f,a,u,v,t,rfl,rfl,d⟩
  apply liftLayers u v t a
  intro i
  exact (h _ _ (d i)).trans_eq (by ring)

def layers3 (n : Fin 4 → ℕ) [∀ i, NeZero (n i)] (b : ℝ) :=
  extend (ZMod (n 0)) b (extend (ZMod (n 1)) b (extend (ZMod (n 2)) b (seed n b)))
def Cover3 (n : Fin 4 → ℕ) [∀ i, NeZero (n i)] (b : ℝ) :=
  ∀ c : Face n → ℝ, Supported c → ∃ x y z : W n, ∃ i j k : ℝ,
    layers3 n b x i ∧ layers3 n b y j ∧ layers3 n b z k ∧
    cen b (obs loopFace c) = x+y+z ∧ mass c=i+j+k

theorem upperFromConstants (b C : ℝ) (cov : Cover3 n b)
    (h : ∀ c : Face n → ℝ, OnePlane c → single b c ≤ C*mass c)
    (c : Face n → ℂ) (hc : SupportedC c) : singleC b c ≤ 3*C*cmass c := by
  apply complexUpper _ _ _ c hc
  have g : Good b C (layers3 n b) :=
    extendGood _ (extendGood _ (extendGood _ (seedGood b C h)))
  intro a ha
  obtain ⟨x,y,z,i,j,k,u,v,w,q,r⟩ := cov a ha
  change pairV b (cen b (obs loopFace a)) (cen b (obs loopFace a)) ≤ _
  rw [q,r]
  linarith [threeCost b x y z,g _ _ u,g _ _ v,g _ _ w]
end Slice.Lattice
