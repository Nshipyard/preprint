import Reduction
noncomputable section
namespace Slice.Lattice
open Finset
open scoped Classical
set_option maxHeartbeats 1300000
variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]

theorem realTest (b C : ℝ)
    (h : ∀ c : Face n → ℂ, SupportedC c → singleC b c ≤ C*cmass c)
    (c : Face n → ℝ) (hc : Supported c) : single b c ≤ C*mass c := by
  have t := h (fun p => (c p : ℂ)) (fun p hp => hc p (by intro e; simp [e] at hp))
  have z : single (n:=n) b (fun _ => 0) = 0 := by
    simp [single,energyV,cen,obs]
  simp only [singleC,splitMass,Complex.ofReal_re,Complex.ofReal_im,z,add_zero] at t
  simpa [mass] using t

def AllUpper (C : ℝ) := ∀ (n : Fin 4 → ℕ) [∀ i, NeZero (n i)], (∀ i, 4 ≤ n i) →
  ∀ b : ℝ, 0 ≤ b → ∀ c : Face n → ℂ, SupportedC c →
  singleC b c ≤ C/(1+b)^2 * cmass c
def ConstantUpper (C : ℝ) := ∀ (n : Fin 4 → ℕ) [∀ i, NeZero (n i)], (∀ i, 4 ≤ n i) →
  ∀ b : ℝ, 0 ≤ b → ∀ c : Face n → ℝ, OnePlane c →
  single b c ≤ C/(1+b)^2 * mass c
def Reflections := ∀ (n : Fin 4 → ℕ) [∀ i, NeZero (n i)], (∀ i, 4 ≤ n i) →
  ∀ b : ℝ, 0 ≤ b → Cover3 n b
theorem necessary {C : ℝ} (h : AllUpper C) : ConstantUpper C := by
  intro m inst size b hb c hc
  exact realTest b _ (h m size b hb) c hc.1
theorem equivalent (r : Reflections) :
    (∃ C : ℝ, AllUpper C) ↔ ∃ C : ℝ, ConstantUpper C := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,necessary h⟩
  rintro ⟨C,h⟩
  refine ⟨3*C,?_⟩
  intro m inst size b hb c hc
  rw [mul_div_assoc]
  exact upperFromConstants b _ (r m size b hb) (h m size b hb) c hc

theorem breakUpper (w : ∀ C : ℝ, ∃ (m : Fin 4 → ℕ) (_ : ∀ i, NeZero (m i)),
    (∀ i, 4 ≤ m i) ∧ ∃ b : ℝ, 0 ≤ b ∧ ∃ c : Face m → ℝ, OnePlane c ∧
      C/(1+b)^2 * mass c < single b c) :
    ¬ ∃ C : ℝ, AllUpper C := by
  rintro ⟨C,h⟩
  obtain ⟨m,inst,size,b,hb,c,hc,bad⟩ := w C
  exact bad.not_ge (necessary h m size b hb c hc)
end Slice.Lattice
