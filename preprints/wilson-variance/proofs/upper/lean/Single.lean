import Mean
noncomputable section
namespace Slice.Lattice
open Finset MeasureTheory
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 90000
variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]
abbrev W (n : Fin 4 → ℕ) := Obs (Config (Bond n))
def law (n : Fin 4 → ℕ) [∀ i, NeZero (n i)] (b : ℝ) :=
  avg (base (Bond n)) (density (loopFace (n:=n)) b)
def cen (b : ℝ) (f : W n) : W n := f - (law n b f / law n b 1) • 1
def energyV (b : ℝ) (f : W n) := law n b (cen b f * cen b f) / law n b 1
def single (b : ℝ) (c : Face n → ℝ) := energyV b (obs loopFace c)
def singleC (b : ℝ) (c : Face n → ℂ) :=
  single b (fun p => (c p).re) + single b (fun p => (c p).im)
theorem expandV (b : ℝ) (f : W n) :
    energyV b f = law n b (f*f) / law n b 1 - (law n b f / law n b 1)^2 := by
  have t : 0 < law n b 1 := partition _ _
  simp only [energyV,cen,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,
    map_sub,map_smul,smul_eq_mul]
  field_simp
  ring
theorem discard (b : ℝ) (f : W n) :
    energyV b f ≤ law n b (f*f) / law n b 1 := by
  rw [expandV]; exact sub_le_self _ (sq_nonneg _)
theorem complexUpper (b C : ℝ)
    (h : ∀ c : Face n → ℝ, Supported c → single b c ≤ C*mass c)
    (c : Face n → ℂ) (hc : SupportedC c) : singleC b c ≤ C*cmass c := by
  rw [splitMass,mul_add]
  exact add_le_add (h _ (fun p hp => hc p (by intro he; simp [he] at hp)))
    (h _ (fun p hp => hc p (by intro he; simp [he] at hp)))
theorem haarUpper (size : ∀ i, 4 ≤ n i) (c : Face n → ℝ) :
    single 0 c ≤ 1/4 * mass c := by
  have inj (p : Face n) : Function.Injective (loopFace p) :=
    (noRepeat size p).comp orderFace.injective
  have sep (p q : Face n) (h : p≠q) :
      (∀ a, loopFace q a ≠ loopFace p 0) ∨ (∀ a, loopFace q a ≠ loopFace p 1) := by
    by_contra! bad
    obtain ⟨⟨a,s⟩,⟨b,t⟩⟩ := bad
    exact h (unique_pair (e:=loopFace p 0) (d:=loopFace p 1) size
      ⟨orderFace 0,rfl⟩ ⟨orderFace 1,rfl⟩ ⟨orderFace a,s⟩ ⟨orderFace b,t⟩
      (fun eq => zero_ne_one (inj p eq)))
  have r := uniform (loopFace (n:=n)) loopFace c inj sep
  apply le_trans (discard _ _)
  unfold wilsonLoss reading at r
  unfold law
  rw [show mass c = 8*(avg (base (Bond n)) (density loopFace 0)
    (obs loopFace c * obs loopFace c) / (2*avg (base (Bond n)) (density loopFace 0) 1)) by
    rw [r];ring]
  exact le_of_eq (by ring)
end Slice.Lattice
