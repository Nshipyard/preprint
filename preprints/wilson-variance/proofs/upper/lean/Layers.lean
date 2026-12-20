import Single
noncomputable section
namespace Slice.Lattice
open Finset
set_option maxHeartbeats 1200000
variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]
variable {A : Type} [Fintype A]
def pairV (b : ℝ) (x y : W n) := law n b (x*y) / law n b 1
theorem flipV (b : ℝ) (x y : W n) : pairV b x y = pairV b y x := by
  unfold pairV
  rw [mul_comm]
theorem expandSum (b : ℝ) (f : A → W n) :
    pairV b (∑ i, f i) (∑ i, f i) = ∑ i, ∑ j, pairV b (f i) (f j) := by
  simp only [pairV,sum_mul,mul_sum,map_sum,sum_div]
  rw [sum_comm]
theorem subPair (b : ℝ) (x y z w : W n) :
    pairV b (x-y) (z-w) = pairV b x z - pairV b x w - (pairV b y z - pairV b y w) := by
  simp only [pairV,sub_mul,mul_sub,map_sub,sub_div]
  ring

-- f i j is profile i placed at layer j.
def Mirror (b : ℝ) (f : A → A → W n) :=
  ∀ i j, 0 ≤ pairV b (f i i - f j i) (f i j - f j j)
def StationaryRows (b : ℝ) (f : A → A → W n) :=
  ∀ i k, (∑ j, pairV b (f i i) (f i j)) = ∑ j, pairV b (f i k) (f i j)
omit [Fintype A] in
theorem mirrorPair {b : ℝ} {f : A → A → W n} (h : Mirror b f) (i j : A)
    (sym : pairV b (f j i) (f i j) = pairV b (f i i) (f j j)) :
    2*pairV b (f i i) (f j j) ≤ pairV b (f i i) (f i j) + pairV b (f j j) (f j i) := by
  have r := h i j
  rw [subPair,sym,flipV b (f j i) (f j j)] at r
  linarith

def ReflectionSym (b : ℝ) (f : A → A → W n) :=
  ∀ i j, pairV b (f j i) (f i j) = pairV b (f i i) (f j j)
theorem flatten {b : ℝ} {f : A → A → W n} (h : Mirror b f) (s : ReflectionSym b f) :
    pairV b (∑ i, f i i) (∑ i, f i i) ≤ ∑ i, ∑ j, pairV b (f i i) (f i j) := by
  have r := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
    (fun j _ => mirrorPair h i j (s i j)))
  simp only [← mul_sum,sum_add_distrib] at r
  rw [sum_comm (f:=fun i j => pairV b (f j j) (f j i))] at r
  rw [expandSum]
  linarith

theorem copyCost {b : ℝ} {f : A → A → W n} (t : StationaryRows b f) (i : A) :
    pairV b (∑ j, f i j) (∑ j, f i j) =
      Fintype.card A * (∑ j, pairV b (f i i) (f i j)) := by
  rw [expandSum]
  simp_rw [← t i]
  simp
theorem liftLayers [Nonempty A] {b : ℝ} {f : A → A → W n}
    (h : Mirror b f) (s : ReflectionSym b f) (t : StationaryRows b f)
    (m : A → ℝ) (C : ℝ)
    (bound : ∀ i, pairV b (∑ j, f i j) (∑ j, f i j) ≤ Fintype.card A * (C*m i)) :
    pairV b (∑ i, f i i) (∑ i, f i i) ≤ C*∑ i,m i := by
  apply le_trans (flatten h s)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have a := bound i
  rw [copyCost t] at a
  exact le_of_mul_le_mul_left a (by positivity)
end Slice.Lattice
