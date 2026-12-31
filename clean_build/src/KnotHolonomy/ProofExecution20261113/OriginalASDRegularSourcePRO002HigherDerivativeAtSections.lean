import KnotHolonomy.ProofExecution20261113.OriginalASDActualMetricTraceCommutesWithHigherCovariantJets

noncomputable section
open Set Filter Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherDerivativeAtSections

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

/-- Sections of the actual original adjoint bundle that are differentiable at
one specified physical point. This is an algebraic subspace of sections, with
no new measurable frame or Sobolev admission assumption. -/
def differentiableSectionsAt (q : ASDGeometry.Complement S.completion) :
    Submodule ℝ (ASDAdjoint.Section S.bundle) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact {
    carrier := {σ | MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun x => (⟨x, σ x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) q}
    zero_mem' := mdifferentiableAt_zeroSection ℝ (ASDAdjoint.Fiber S.bundle)
    add_mem' := by
      intro σ τ hσ hτ
      exact mdifferentiableAt_add_section hσ hτ
    smul_mem' := by
      intro c σ hσ
      exact hσ.smul_const_section }

/-- Evaluation of the unchanged original connection is real-linear on the
actual differentiable sections at q. Only the original Leibniz and additivity
laws are used; no global smoothness of the chosen anchored frame is needed. -/
def nativeDerivativeAtLinear (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    differentiableSectionsAt S q →ₗ[ℝ]
      (TangentSpace (𝓡 4) q →L[ℝ] ASDAdjoint.Fiber S.bundle q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact {
    toFun := fun σ => S.nativeAdjoint.val σ.val q
    map_add' := by
      intro σ τ
      exact S.nativeAdjoint.val.isCovariantDerivativeOnUniv.add σ.property τ.property
    map_smul' := by
      intro c σ
      have h := S.nativeAdjoint.val.isCovariantDerivativeOnUniv.leibniz σ.property
        (mdifferentiableAt_const (c := c))
      have hconst : ((fun _ : ASDGeometry.Complement S.completion => c) • σ.val) = c • σ.val := by
        funext x
        rfl
      rw [hconst] at h
      simpa [mvfderiv] using h }

theorem nativeDerivativeAtLinear_value (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ σ : differentiableSectionsAt S q,
      nativeDerivativeAtLinear S q σ = S.nativeAdjoint.val σ.val q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro σ
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherDerivativeAtSections
