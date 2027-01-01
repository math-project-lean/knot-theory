import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
import P044ColourAlgebra

/-! Intrinsic transport through GP03's actual retained surface embedding.
The model vector space below is definitionally the tangent-space carrier
used by these two-dimensional manifolds. Every differential is explicitly
formed with the actual original surface charts, not a substituted chart.
This helper still requires PH03's internally proved reference curvature
and cap-overlap zero provider before it becomes the final PH03 output. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044SurfaceExtension
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open GP031045V2 GP031047 GP031050 GP031052
open _root_.Topology
attribute [local instance] quotientTopology
local notation "I2" => 𝓡 2
local notation "I4" => 𝓘(ℝ, E4)
local notation "V2" => EuclideanSpace ℝ (Fin 2)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

abbrev Sigma := OriginalSigma x d S.completion
abbrev Retained := ↑(originalSurfacePortion x d S.completion)
abbrev SigmaCurvature := Sigma x d n S → V2 [×2]→L[ℝ] ℂ

/-- The literal actual retained-surface derivative, with the original
surface chart instance fixed inside the definition. -/
def retainedDerivative (z : Retained x d n S) : V2 →L[ℝ] V2 := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  exact mfderiv I2 I2 (retainedInDivisor x d S.completion) z

/-- The actual derivative from the open retained surface to the original
completed surface, with its original chart instance. -/
def surfaceSubtypeDerivative (z : Retained x d n S) : V2 →L[ℝ] V2 := by
  letI := S.completion.surfaceCharts
  exact mfderiv I2 I2 (fun p : Retained x d n S => p.val) z

/-- The derivative of the actual retained embedding is an isomorphism of
its actual two-dimensional tangent spaces. -/
theorem retained_derivative_bijective (z : Retained x d n S) :
    Function.Bijective (retainedDerivative x d n S z) := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  letI := GP031045V2.actualPieceChartedSpace x d S.completion
  letI := originalSigmaChartedSpace x d S.completion
  have hinj := originalSurfacePointInX_tangent_injective x d S.completion
    (GP031044Record.actual_same_completion x d n S) z
  have hchain := mfderiv_comp z
    ((originalSigma_inclusion_smooth x d S.completion
      (GP031044Record.actual_same_completion x d n S)).mdifferentiable (by simp)).mdifferentiableAt
    ((retainedInSigma_smooth x d S.completion
      (GP031044Record.actual_same_completion x d n S)).mdifferentiable (by simp)).mdifferentiableAt
  have hfun : (fun y : Retained x d n S => (retainedInDivisor x d S.completion y).val) =
      originalSurfacePointInX x d S.completion := by
    rfl
  have hi : Function.Injective (mfderiv I2 I2 (retainedInDivisor x d S.completion) z) := by
    intro v w hvw
    apply hinj
    have := congrArg (mfderiv I2 I4 (fun p : Sigma x d n S => p.val)
      (retainedInDivisor x d S.completion z)) hvw
    have hh := (congrArg (fun L : V2 →L[ℝ] E4 => L v) hchain).trans
      (this.trans (congrArg (fun L : V2 →L[ℝ] E4 => L w) hchain).symm)
    change (mfderiv I2 I4 (originalSurfacePointInX x d S.completion) z) v =
      (mfderiv I2 I4 (originalSurfacePointInX x d S.completion) z) w at hh
    exact hh
  exact ⟨hi, (LinearMap.injective_iff_surjective (f :=
    (mfderiv I2 I2 (retainedInDivisor x d S.completion) z).toLinearMap)).mp hi⟩

def retainedTangentEquiv (z : Retained x d n S) : V2 ≃L[ℝ] V2 :=
  ContinuousLinearEquiv.ofBijective (retainedDerivative x d n S z)
    (LinearMap.ker_eq_bot.mpr (retained_derivative_bijective x d n S z).1)
    (LinearMap.range_eq_top.mpr (retained_derivative_bijective x d n S z).2)

/-- Pull a native original form back to the retained domain and push it
forward with the actual inverse differential; negate for the colour root. -/
def transported (Omega : EndpointIndexContracts.SurfaceCurvature S.completion)
    (z : Retained x d n S) : V2 [×2]→L[ℝ] ℂ :=
  -((Omega z.val).compContinuousLinearMap
    (fun _ => (surfaceSubtypeDerivative x d n S z).comp
      (retainedTangentEquiv x d n S z).symm.toContinuousLinearMap))

/-- A global form on the literal compact fixed surface; no ambient
measure restriction or coordinate-volume substitution occurs. -/
def extend (Omega : EndpointIndexContracts.SurfaceCurvature S.completion) :
    SigmaCurvature x d n S := by
  classical
  exact fun y =>
    if h : ∃ z : Retained x d n S, retainedInDivisor x d S.completion z = y then
      transported x d n S Omega (Classical.choose h)
    else 0

#print axioms retained_derivative_bijective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044SurfaceExtension
