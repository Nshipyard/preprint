import Interacting
noncomputable section
namespace Slice.Lattice
open MeasureTheory Finset
variable {E P A : Type} [Fintype E] [Fintype P] [Fintype A]
/-- Full coefficient inequality on an explicitly volume-dependent coupling window.
    p lists both time copies with their signs absorbed in c. -/
theorem window (faces : A → Fin 4 → E) (p : P → Fin 4 → E)
    (c : P → ℝ) (b m : ℝ) (hb : 0 ≤ b)
    (inj : ∀ i, Function.Injective (p i))
    (sep : ∀ i j, i ≠ j → (∀ a, p j a ≠ p i 0) ∨ (∀ a, p j a ≠ p i 1))
    (copy : mass c = 2*m) (small : b*Fintype.card A ≤ 3/8) :
    8*m/((4+6*b)*(44+83*b)) ≤ wilsonLoss faces p b c := by
  have mn : 0 ≤ mass c := sum_nonneg fun _ _ => sq_nonneg _
  have h := positiveCoupling faces p c b hb inj sep
  apply le_trans _ h
  have e : 1/4 ≤ Real.exp (-2*(b*Fintype.card A)) := by
    linarith [Real.add_one_le_exp (-2*(b*Fintype.card A))]
  apply le_trans _ (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ mass c/8))
  rw [div_le_iff₀ (by positivity)]
  have k : (176:ℝ) ≤ (4+6*b)*(44+83*b) := by nlinarith
  linarith [mul_le_mul_of_nonneg_left k mn]
end Slice.Lattice
