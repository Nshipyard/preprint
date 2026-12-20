import Ordinary
open Matrix
namespace Ordinary
abbrev Frame := Matrix (Fin 3) (Fin 3) ℝ

/-- Pair traces give the Gram identity. A right inverse of the original
frame then reconstructs an orthogonal change of frame. -/
theorem frameOrthogonal (B C D : Frame) (inv : B * D = 1)
    (gram : C.transpose * C = B.transpose * B) :
    (C * D).transpose * (C * D) = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc C.transpose, gram,
    Matrix.mul_assoc B.transpose, inv, Matrix.mul_one, ← transpose_mul, inv, transpose_one]

/-- Mixed trace data determine the transported rotation after accounting
for both local changes of frame. -/
theorem mixedFrame (B C D E F G U V : Frame) (ix : B*D = 1) (iy : E*G = 1)
    (gx : C.transpose*C = B.transpose*B) (gy : F.transpose*F = E.transpose*E)
    (mix : C.transpose*V*F = B.transpose*U*E) :
    V = (C*D)*U*(F*G).transpose := by
  have hx := mul_eq_one_comm.mp (frameOrthogonal B C D ix gx)
  have hy := mul_eq_one_comm.mp (frameOrthogonal E F G iy gy)
  have mid : (C*D).transpose*V*(F*G) = U := by
    rw [transpose_mul, Matrix.mul_assoc D.transpose, ← Matrix.mul_assoc _ F,
        Matrix.mul_assoc D.transpose, mix, Matrix.mul_assoc D.transpose _ G, Matrix.mul_assoc _ E, iy, Matrix.mul_one,
        ← Matrix.mul_assoc, ← transpose_mul, ix, transpose_one, Matrix.one_mul]
  rw [← mid, ← Matrix.mul_assoc (C*D), ← Matrix.mul_assoc (C*D), hx,
    Matrix.one_mul, Matrix.mul_assoc, hy, Matrix.mul_one]

#print axioms frameOrthogonal
#print axioms mixedFrame
end Ordinary
