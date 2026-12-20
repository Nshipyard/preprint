import AllCoupling
noncomputable section
namespace Slice.Lattice
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 90000
variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]
def SupportedC (c : Face n → ℂ) := ∀ p, c p ≠ 0 → p.2.val.2 ≠ 3 ∧ p.1 3 = 0
def cmass (c : Face n → ℂ) := ∑ p, ‖c p‖^2
def diff (c : Face n → ℂ) (k : ZMod (n 3)) (x : Config (Bond n)) : ℂ :=
  ∑ p, (c p - c (timeShift n k p)) * (trace (loopFace p) x : ℂ)
def power (c : Face n → ℂ) (k : ZMod (n 3)) : Obs (Config (Bond n)) :=
  ⟨fun x => ‖diff c k x‖^2, by unfold diff; fun_prop⟩
def twoSlice (c : Face n → ℂ) (k : ZMod (n 3)) (b : ℝ) :=
  let L := avg (base (Bond n)) (density (loopFace (n:=n)) b)
  L (power c k) / (2*L 1)

theorem splitMass (c : Face n → ℂ) :
    cmass c = mass (fun p => (c p).re) + mass (fun p => (c p).im) := by
  simp only [cmass,mass,Complex.sq_norm,Complex.normSq_apply,sum_add_distrib]
  simp only [sq]

theorem splitPower (c : Face n → ℂ) (k : ZMod (n 3)) :
    power c k =
      let F := obs loopFace (delta (fun p => (c p).re) k)
      let H := obs loopFace (delta (fun p => (c p).im) k)
      F*F+H*H := by
  ext x
  simp [power,Complex.sq_norm,Complex.normSq_apply,diff,Complex.re_sum,Complex.im_sum,
    obs,delta,ContinuousMap.sum_apply]

theorem complexWilson (size : ∀ i, 4 ≤ n i) (c : Face n → ℂ) (hc : SupportedC c)
    (k : ZMod (n 3)) (hk : k≠0) (b : ℝ) (hb : 0≤b) :
    8*cmass c/((4+6*b)*(44+83*b)) ≤ twoSlice c k b ∧
    8*cmass c/((7/2+6*b)*(143/4+82*b)) ≤ twoSlice c k b := by
  have r := allCoupling size (fun p => (c p).re)
    (fun p hp => hc p (by intro he; simp [he] at hp)) k hk b hb
  have t := allCoupling size (fun p => (c p).im)
    (fun p hp => hc p (by intro he; simp [he] at hp)) k hk b hb
  simp only [twoSlice,splitPower,map_add,splitMass,mul_add (8:ℝ),add_div]
  exact ⟨add_le_add r.1 t.1,add_le_add r.2 t.2⟩

theorem betaLarge (size : ∀ i, 4 ≤ n i) (c : Face n → ℂ) (hc : SupportedC c)
    (k : ZMod (n 3)) (hk : k≠0) (b : ℝ) (hb : 1≤b) :
    64*cmass c/(8949*b^2) ≤ twoSlice c k b := by
  have u : 0 < b := by linarith
  apply le_trans _ (complexWilson size c hc k hk b u.le).2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have p : 64*((7/2+6*b)*(143/4+82*b)) ≤ 8*(8949*b^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) u.le]
  have m : 0 ≤ cmass c := sum_nonneg fun _ _ => sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right p m]

theorem convergentReadings (m : ℕ → Fin 4 → ℕ) [∀ j i, NeZero (m j i)]
    (size : ∀ j i, 4 ≤ m j i) (c : ∀ j, Face (m j) → ℂ)
    (hc : ∀ j, SupportedC (c j)) (k : ∀ j, ZMod (m j 3)) (hk : ∀ j, k j ≠ 0)
    (b : ℝ) (hb : 0 ≤ b) (M : ℝ) (fixed : ∀ j, cmass (c j) = M)
    (D : ℝ) (conv : Filter.Tendsto (fun j => twoSlice (c j) (k j) b) Filter.atTop (nhds D)) :
    8*M/((7/2+6*b)*(143/4+82*b)) ≤ D := by
  apply fixedWindow conv
  intro j
  rw [← fixed j]
  exact (complexWilson (size j) (c j) (hc j) (k j) (hk j) b hb).2
end Slice.Lattice
