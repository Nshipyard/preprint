import SectionTwo

/- Normalized spectrum of a positive trace-class transfer matrix.
Remove one maximal state. Pad finite lists by zero. h is log λ₀. -/
namespace OneBoxV1
open Real
noncomputable section

structure Spectrum where
  h : ℝ
  r : ℕ → ℝ
  nn : ∀ i, 0 ≤ r i
  bound : ∀ i, r i ≤ 1
  finite : Summable r

namespace Spectrum
variable (A : Spectrum)

def mass (t : ℕ) := ∑' i, A.r i ^ t
def X (t : ℕ) := log (1 + A.mass t)
def logZ (t : ℕ) := (t : ℝ)*A.h + A.X t

theorem summablePower {t : ℕ} (ht : 0 < t) :
    Summable (fun i => A.r i ^ t) :=
  A.finite.of_nonneg_of_le (fun i => pow_nonneg (A.nn i) t) (fun i => by
    simpa using pow_le_pow_of_le_one (A.nn i) (A.bound i) (show 1 ≤ t from ht))

theorem nonneg (t : ℕ) : 0 ≤ A.mass t := tsum_nonneg fun i => pow_nonneg (A.nn i) t

theorem xpos (t : ℕ) : 0 ≤ A.X t :=
  Real.log_nonneg (by linarith [A.nonneg t])

theorem expX (t : ℕ) : exp (A.X t) = 1 + A.mass t :=
  Real.exp_log (by linarith [A.nonneg t])

theorem single {t : ℕ} (ht : 0 < t) (i : ℕ) : A.r i ^ t ≤ A.mass t :=
  (A.summablePower ht).le_tsum i (fun j _ => pow_nonneg (A.nn j) t)

theorem anti {t : ℕ} (ht : 0 < t) : A.X (2*t) ≤ A.X t := by
  apply Real.log_le_log (by linarith [A.nonneg (2*t)] : 0 < 1 + A.mass (2*t))
  have h : A.mass (2*t) ≤ A.mass t :=
    (A.summablePower (by omega : 0 < 2*t)).tsum_le_tsum
      (fun i => pow_le_pow_of_le_one (A.nn i) (A.bound i) (by omega : t ≤ 2*t))
      (A.summablePower ht)
  linarith

theorem square {t : ℕ} (ht : 0 < t) : A.mass (2*t) ≤ A.mass t ^ 2 := by
  have h := A.summablePower ht
  rw [sq, mass, mass, ← h.tsum_mul_left]
  apply (A.summablePower (by omega : 0 < 2*t)).tsum_le_tsum _ (h.mul_left (A.mass t))
  intro i
  rw [Nat.mul_comm 2 t, pow_mul, sq]
  exact mul_le_mul_of_nonneg_right (A.single ht i) (pow_nonneg (A.nn i) t)

theorem time {t : ℕ} (ht : 0 < t) : A.X (2*t) ≤ F (A.X t) := by
  unfold F
  rw [A.expX, add_sub_cancel_left]
  apply Real.log_le_log (by linarith [A.nonneg (2*t)] : 0 < 1 + A.mass (2*t))
  linarith [A.square ht]

theorem full {t : ℕ} (ht : 0 < t) : A.logZ (2*t) ≤ 2 * A.logZ t := by
  unfold logZ
  push_cast
  linarith [A.anti ht, A.xpos t]

theorem exchangeStep (B C : Spectrum) {t : ℕ} (ht : 0 < t)
    (swap₁ : B.logZ t = C.logZ (2*(2*t)))
    (swap₂ : A.logZ t = C.logZ (2*t))
    (swap₃ : B.logZ (2*t) = A.logZ (2*(2*t))) :
    exchange (A.X t) (B.X t) := by
  have upper : B.logZ t ≤ 2 * A.logZ t := by
    rw [swap₁, swap₂]
    exact C.full (by omega)
  have lower : 4*(t:ℝ)*A.h ≤ B.logZ (2*t) := by
    rw [swap₃]
    unfold logZ
    push_cast
    linarith [A.xpos (2*(2*t))]
  unfold logZ at upper lower
  push_cast at upper lower
  unfold exchange H
  constructor
  · linarith [B.anti ht]
  · linarith [B.time ht]

end Spectrum
end
end OneBoxV1
