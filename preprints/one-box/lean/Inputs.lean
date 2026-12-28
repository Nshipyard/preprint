import Mathlib
/-! The two inputs of ONE-BOX.md that were only on paper: identity (*) and C >= 0, nonincreasing.
    h a = -E_0(a) ; X a b = excited weight at width a, time b.
    Hypotheses: side-swap symmetry of ln Z, X >= 0, X nonincreasing in time, h(b)/b bounded below. No convexity is needed. -/
namespace Inputs
theorem casimir (h : ℕ → ℝ) (X : ℕ → ℕ → ℝ) (M : ℝ)
    (sym : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (b:ℝ)*h a + X a b = a*h b + X b a)
    (pos : ∀ a b, 0 ≤ X a b)
    (anti : ∀ w a b : ℕ, 1 ≤ a → a ≤ b → X w b ≤ X w a)
    (lb : ∀ b : ℕ, 1 ≤ b → -M ≤ h b / b) :
    ∃ C : ℕ → ℝ, (∀ a, 1 ≤ a → 0 ≤ C a) ∧ (∀ a b, 1 ≤ a → a ≤ b → C b ≤ C a) ∧
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (b:ℝ)*C a - a*C b = X b a - X a b) := by
  let S : Set ℝ := {t | ∃ b : ℕ, 1 ≤ b ∧ t = h b / b}
  have hne : S.Nonempty := ⟨h 1 / (1:ℕ), 1, le_refl _, rfl⟩
  have hbd : BddBelow S := ⟨-M, by rintro t ⟨b, hb, rfl⟩; exact lb b hb⟩
  set p := sInf S with hp
  have ple : ∀ b : ℕ, 1 ≤ b → p ≤ h b / b := fun b hb => csInf_le hbd ⟨b, hb, rfl⟩
  refine ⟨fun a => h a - p*a, ?_, ?_, ?_⟩
  · intro a ha
    have hapos : (0:ℝ) < a := by exact_mod_cast ha
    have := (le_div_iff₀ hapos).1 (ple a ha)
    simp only; linarith
  · intro a a' ha haa
    have ha' : 1 ≤ a' := ha.trans haa
    have hd : (0:ℝ) ≤ (a':ℝ) - a := by have : (a:ℝ) ≤ a' := by exact_mod_cast haa
                                       linarith
    simp only
    refine le_of_forall_pos_le_add fun e he => ?_
    -- choose c with h c / c close to p, then b large
    set D : ℝ := (a':ℝ) - a + 1 with hD
    have hDpos : 0 < D := by linarith
    obtain ⟨t, ⟨c, hc, rfl⟩, htc⟩ := exists_lt_of_csInf_lt hne (show sInf S < p + e/(2*D) by
      have : 0 < e/(2*D) := by positivity
      linarith)
    have hcpos : (0:ℝ) < c := by exact_mod_cast hc
    set B : ℝ := D * X c 1 + X a 1 with hB
    obtain ⟨b, hb⟩ := exists_nat_gt (2*B/e)
    have hBnn : 0 ≤ B := by have := pos c 1; have := pos a 1; positivity
    have hbpos : (0:ℝ) < b := lt_of_le_of_lt (by positivity) hb
    have hb1 : 1 ≤ b := by exact_mod_cast hbpos
    have hBb : B / b < e/2 := by
      rw [div_lt_iff₀ he] at hb; rw [div_lt_iff₀ hbpos]; linarith
    -- t_b <= t_c + X c 1 / b
    have h1 : h b / b ≤ h c / c + X c 1 / b := by
      have s := sym c b hc hb1
      have x1 := pos b c
      have x2 := anti c 1 b (le_refl _) hb1
      have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
      have key : (c:ℝ)*h b ≤ b*h c + c*X c 1 := by nlinarith [pos c 1]
      rw [div_add_div _ _ hcpos.ne' hbpos.ne', div_le_div_iff₀ hbpos (by positivity)]
      nlinarith
    -- h a' <= h a + (a'-a) t_b + X a 1 / b
    have h2 : h a' ≤ h a + ((a':ℝ)-a)*(h b / b) + X a 1 / b := by
      have s1 := sym a b ha hb1
      have s2 := sym a' b ha' hb1
      have y1 := pos a' b
      have y2 := anti b a a' ha haa
      have y3 := anti a 1 b (le_refl _) hb1
      have key : (b:ℝ)*h a' ≤ b*h a + (a'-a)*h b + X a 1 := by linarith
      have : h a + ((a':ℝ)-a)*(h b / b) + X a 1 / b = (b*h a + (a'-a)*h b + X a 1)/b := by field_simp
      rw [this, le_div_iff₀ hbpos]; linarith
    have h3 : ((a':ℝ)-a)*(h b / b) ≤ (a'-a)*(p + e/(2*D) + X c 1 / b) :=
      mul_le_mul_of_nonneg_left (by linarith) hd
    have h4 : ((a':ℝ)-a)*(e/(2*D)) ≤ e/2 := by
      have : e/2 = D*(e/(2*D)) := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : ((a':ℝ)-a)*(X c 1 / b) + X a 1 / b ≤ B/b := by
      have : B/b = D*(X c 1 / b) + X a 1 / b := by rw [hB]; ring
      rw [this]
      have : 0 ≤ X c 1 / b := div_nonneg (pos c 1) hbpos.le
      nlinarith
    nlinarith
  · intro a b ha hb
    have := sym a b ha hb
    simp only; linarith
end Inputs
#print axioms Inputs.casimir
