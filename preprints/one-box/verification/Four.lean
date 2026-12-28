import Spectrum

namespace OneBoxV1
open Real
noncomputable section

/-- One fixed theory on all spatial widths. Only time-space swaps are used. -/
structure Boxes where
  data : ℕ → ℕ → ℕ → Spectrum
  swapX : ∀ x y z t : ℕ, 0 < x → 0 < y → 0 < z → 0 < t →
    (data x y z).logZ t = (data t y z).logZ x
  swapY : ∀ x y z t : ℕ, 0 < x → 0 < y → 0 < z → 0 < t →
    (data x y z).logZ t = (data x t z).logZ y
  swapZ : ∀ x y z t : ℕ, 0 < x → 0 < y → 0 < z → 0 < t →
    (data x y z).logZ t = (data x y t).logZ z

namespace Boxes
variable (W : Boxes)
def box (a : ℕ) := W.data (2*a) (2*a) (2*a)
def U (a : ℕ) := (W.box a).X a

theorem widen {a : ℕ} (ha : 0 < a) :
    ∃ x y z : ℝ, exchange (W.U a) x ∧ exchange x y ∧ exchange y z ∧
    0 ≤ z ∧ W.U (2*a) ≤ F z := by
  let b := 2*a
  let c := 2*b
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  refine ⟨(W.data c b b).X a, (W.data c c b).X a, (W.data c c c).X a, ?_, ?_, ?_,
    (W.data c c c).xpos a, (W.data c c c).time ha⟩
  · exact (W.data b b b).exchangeStep (W.data c b b) (W.data a b b) ha
      (W.swapX c b b a hc hb hb ha) (W.swapX b b b a hb hb hb ha)
      (W.swapX c b b b hc hb hb hb)
  · exact (W.data c b b).exchangeStep (W.data c c b) (W.data c a b) ha
      (W.swapY c c b a hc hc hb ha) (W.swapY c b b a hc hb hb ha)
      (W.swapY c c b b hc hc hb hb)
  · exact (W.data c c b).exchangeStep (W.data c c c) (W.data c c a) ha
      (W.swapZ c c c a hc hc hc ha) (W.swapZ c c b a hc hc hb ha)
      (W.swapZ c c c b hc hc hc hb)

theorem gap {L : ℕ} (hL : 0 < L) (start : W.U L ≤ 99/10000)
    (k i : ℕ) (hi : 0 < (W.box (2^k * L)).r i) :
    log (20/19) / (L : ℝ) ≤ -log ((W.box (2^k * L)).r i) := by
  let s (n : ℕ) := W.U (2^n * L) / value 99
  have pos : 0 < value 99 := by norm_num [value]
  have cancel (n : ℕ) : s n * value 99 = W.U (2^n * L) :=
    div_mul_cancel₀ _ pos.ne'
  apply fourGap s _ _ _ (by exact_mod_cast hL) k
  · rw [cancel, U, Spectrum.expX, add_sub_cancel_left]
    let t := 2^k * L
    have h : (2:ℝ)^k * L = (t:ℝ) := by simp [t]
    rw [h, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hi]
    exact (W.box t).single (by unfold t; positivity) i
  · intro n
    exact div_nonneg ((W.box _).xpos _) pos.le
  · apply (div_le_iff₀ pos).mpr
    norm_num [value]
    exact start
  · intro n
    rw [cancel, cancel, pow_succ' 2 n, mul_assoc]
    exact W.widen (by positivity)

end Boxes
end
end OneBoxV1

#print axioms OneBoxV1.Spectrum.square
#print axioms OneBoxV1.Spectrum.exchangeStep
#print axioms OneBoxV1.Boxes.widen
#print axioms OneBoxV1.Boxes.gap
