import Partition
namespace OneBoxV1
open Real

theorem collision (A : Levels) (L : ℕ) :
    (A.top ^ L / A.Z L)^2 + (∑' i, (A.l i ^ L / A.Z L)^2) =
      A.Z (2*L) / (A.Z L)^2 := by
  simp only [div_pow, ← pow_mul, tsum_div_const, ← add_div, Nat.mul_comm L 2]
  rfl

theorem twoPeriods (A : Levels) (L : ℕ) :
    2 * log (A.Z L) - log (A.Z (2*L)) =
      2 * A.normalized.X L - A.normalized.X (2*L) := by
  rw [A.traceLog, A.traceLog]
  unfold Spectrum.logZ
  push_cast
  ring

theorem chargedSquare {u D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    (score : c * u^2 ≤ D * (1 - u^2)) :
    u^2 ≤ D / (D + c) := by
  rw [le_div_iff₀ (add_pos hD hc)]
  nlinarith

end OneBoxV1
#print axioms OneBoxV1.collision
#print axioms OneBoxV1.twoPeriods
#print axioms OneBoxV1.chargedSquare
