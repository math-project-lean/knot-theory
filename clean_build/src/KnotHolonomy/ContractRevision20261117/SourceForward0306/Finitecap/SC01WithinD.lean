import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeLocalD
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology ContinuousAlternatingMap
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem withinD_smooth {s : Set E} (hs : UniqueDiffOn ℝ s) {k : ℕ}
    {a : E → E [⋀^Fin k]→L[ℝ] ℂ} (ha : ContDiffOn ℝ ∞ a s) :
    ContDiffOn ℝ ∞ (extDerivWithin a s) s :=
  (alternatizeUncurryFinCLM (𝕜 := ℝ) (E := E) (F := ℂ) (n := k)).contDiff.comp_contDiffOn
    (ha.fderivWithin hs (by simp))

theorem withinD_complexLinear {s : Set E} {z : E} (hz : UniqueDiffWithinAt ℝ s z) {k : ℕ}
    {a : E → E [⋀^Fin k]→L[ℝ] ℂ} (ha : DifferentiableWithinAt ℝ a s z) (c : ℂ) :
    extDerivWithin (c • a) s z = c • extDerivWithin a s z := by
  unfold extDerivWithin
  rw [fderivWithin_const_smul hz ha]
  ext v
  simp only [alternatizeUncurryFin_apply, _root_.smul_apply, ContinuousAlternatingMap.smul_apply,
    Finset.smul_sum, ← smul_comm c]

#print axioms withinD_smooth
#print axioms withinD_complexLinear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
