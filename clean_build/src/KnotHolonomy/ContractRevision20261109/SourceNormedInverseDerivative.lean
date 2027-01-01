import KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorLocalDiffeomorph

/-! A small coordinate-aware right-inverse derivative identity.  This keeps
the normed tangent identifications explicit before applying it to the
internally supplied actual cap inverse. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Function Filter Topology Manifold
open scoped Topology Manifold
namespace KnotHolonomy.ContractRevision20261109.SourceNormedInverseDerivative

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

theorem normed_right_inverse_derivative (I : ModelWithCorners ℝ F H)
    (f : M→E) (g : E→M) (y : E)
    (hf : MDifferentiableAt I 𝓘(ℝ,E) f (g y))
    (hg : MDifferentiableAt 𝓘(ℝ,E) I g y)
    (he : (f∘g)=ᶠ[𝓝 y] id) (v : E) :
    mvfderiv I f (g y)
      (mfderiv 𝓘(ℝ,E) I g y ((NormedSpace.fromTangentSpace (𝕜:=ℝ) y).symm v))=v := by
  have hc:=mvfderiv_comp_apply y hf hg
    ((NormedSpace.fromTangentSpace (𝕜:=ℝ) y).symm v)
  have hd:fderiv ℝ (f∘g) y=fderiv ℝ (id:E→E) y:=he.fderiv_eq
  have hi:fderiv ℝ (id:E→E) y=ContinuousLinearMap.id ℝ E:=
    (hasFDerivAt_id y).fderiv
  simpa only [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,
    hd,hi,ContinuousLinearMap.id_apply] using hc.symm

#print axioms normed_right_inverse_derivative
end KnotHolonomy.ContractRevision20261109.SourceNormedInverseDerivative
