import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-! The operator-level remarks use bounded observations, e.g. the semigroup
at each time, and a bounded spectral projection. -/
namespace Detection
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem silent_sector (T : ℕ → E →L[ℂ] E) (S : ℕ → F →L[ℂ] F)
    (read : E →L[ℂ] ℂ) (v : E) (k : ℕ) :
    read (((T k).prodMap (S k) (v,0)).1) = read (T k v) ∧
    ((T k).prodMap (S k) (v,0)).2 = 0 := by
  exact ⟨rfl,map_zero (S k)⟩

theorem total_projection (P : E →L[ℂ] E) {V : Set E}
    (h : Dense (Submodule.span ℂ V : Set E)) (hz : ∀ v ∈ V, P v = 0) :
    P = 0 := by
  exact ContinuousLinearMap.ext_on h (fun v hv => hz v hv)

#print axioms silent_sector
#print axioms total_projection
end Detection
