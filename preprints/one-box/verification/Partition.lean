import Four
namespace OneBoxV1
open Real
noncomputable section

/-- Unnormalized positive summable eigenvalues. Remove exactly one top state. -/
structure Levels where
  top : ℝ
  l : ℕ → ℝ
  pos : 0 < top
  nn : ∀ i, 0 ≤ l i
  dom : ∀ i, l i ≤ top
  finite : Summable l

namespace Levels
variable (A : Levels)

def normalized : Spectrum where
  h := log A.top
  r i := A.l i / A.top
  nn i := div_nonneg (A.nn i) A.pos.le
  bound i := (div_le_one A.pos).mpr (A.dom i)
  finite := A.finite.div_const _

def Z (t : ℕ) := A.top ^ t + ∑' i, A.l i ^ t

theorem traceLog (t : ℕ) : log (A.Z t) = A.normalized.logZ t := by
  have hp := A.pos
  have eq : A.Z t = A.top ^ t * (1 + A.normalized.mass t) := by
    unfold Z Spectrum.mass
    rw [mul_add, mul_one, ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro i
    change _ = A.top ^ t * (A.l i / A.top) ^ t
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero t hp.ne')]
  rw [eq, Real.log_mul (pow_ne_zero t hp.ne') (by linarith [A.normalized.nonneg t]),
    Real.log_pow]
  rfl

theorem ratio_test {L : ℕ} (hL : 0 < L) :
    A.normalized.X L ≤ 2 * log (A.Z L) - log (A.Z (2*L)) := by
  rw [A.traceLog, A.traceLog]
  unfold Spectrum.logZ
  push_cast
  linarith [A.normalized.anti hL]

end Levels

theorem gap_from_Z (W : ℕ → ℕ → ℕ → Levels)
    (sx : ∀ x y z t, 0 < x → 0 < y → 0 < z → 0 < t →
      (W x y z).Z t = (W t y z).Z x)
    (sy : ∀ x y z t, 0 < x → 0 < y → 0 < z → 0 < t →
      (W x y z).Z t = (W x t z).Z y)
    (sz : ∀ x y z t, 0 < x → 0 < y → 0 < z → 0 < t →
      (W x y z).Z t = (W x y t).Z z)
    {L : ℕ} (hL : 0 < L)
    (start : let A := W (2*L) (2*L) (2*L)
             2 * log (A.Z L) - log (A.Z (2*L)) ≤ 99/10000)
    (k i : ℕ) :
    let b := 2*(2^k*L)
    let A := W b b b
    0 < A.l i → log (20/19) / (L : ℝ) ≤ -log (A.l i / A.top) := by
  let B : Boxes := {
    data := fun x y z => (W x y z).normalized
    swapX := by
      intro x y z t hx hy hz ht
      rw [← Levels.traceLog, ← Levels.traceLog, sx x y z t hx hy hz ht]
    swapY := by
      intro x y z t hx hy hz ht
      rw [← Levels.traceLog, ← Levels.traceLog, sy x y z t hx hy hz ht]
    swapZ := by
      intro x y z t hx hy hz ht
      rw [← Levels.traceLog, ← Levels.traceLog, sz x y z t hx hy hz ht] }
  have hu : B.U L ≤ 99/10000 :=
    ((W (2*L) (2*L) (2*L)).ratio_test hL).trans start
  intro b A hi
  exact B.gap hL hu k i (div_pos hi A.pos)

end
end OneBoxV1
