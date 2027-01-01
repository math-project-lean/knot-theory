import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15CurvatureDefect

/- Actual GG15 production starting point, not GG15 completion. This constructs
the native sequential candidate and consumes its actual original-B stage ODE.
Zero curvature, commuting the remaining derivatives, and all-direction
parallelism are NOT assumed or asserted here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance affineCurvatureEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance affineCurvatureEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


def affineNativeMap (z : Model 4) (L : Model 4 →L[ℝ] Model 4) (x : Model 4) : Model 4 :=
  z + L (x-z)

theorem affineNativeMap_hasFDerivAt (z : Model 4) (L : Model 4 →L[ℝ] Model 4)
    (x : Model 4) : HasFDerivAt (affineNativeMap z L) L x := by
  have h := (hasFDerivAt_const z x).add
    (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub (hasFDerivAt_const z x)))
  change HasFDerivAt (fun y : Model 4 => z + L (y-z)) L x
  change HasFDerivAt (fun y : Model 4 => z + L (y-z))
    (0 + L.comp (ContinuousLinearMap.id ℝ (Model 4) - 0)) x at h
  simpa only [sub_zero,zero_add,ContinuousLinearMap.comp_id] using h

def affinePullbackCoefficients (B : ActualCoverCoefficients)
    (z : Model 4) (L : Model 4 →L[ℝ] Model 4) : ActualCoverCoefficients :=
  fun x => (B (affineNativeMap z L x)).comp L

theorem affinePullbackCoefficients_derivative
    (B : ActualCoverCoefficients) (z : Model 4) (L : Model 4 →L[ℝ] Model 4)
    (x : Model 4) (hB : DifferentiableAt ℝ B (affineNativeMap z L x))
    (v w : Model 4) :
    fderiv ℝ (affinePullbackCoefficients B z L) x v w =
      fderiv ℝ B (affineNativeMap z L x) (L v) (L w) := by
  have hb := hB.hasFDerivAt.comp x (affineNativeMap_hasFDerivAt z L x)
  have h := hb.clm_comp (hasFDerivAt_const L x)
  have he := congrArg (fun P => P v w) h.fderiv
  change fderiv ℝ (fun y => (B (affineNativeMap z L y)).comp L) x v w = _
  simpa [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply] using he

/-- Pullback curvature on every prefix affine slice is EXACTLY the original
curvature on the projected two tangent slots. No branched projection is used. -/
theorem affinePullbackCoefficients_curvature
    (B : ActualCoverCoefficients) (z : Model 4) (L : Model 4 →L[ℝ] Model 4)
    (x : Model 4) (hB : DifferentiableAt ℝ B (affineNativeMap z L x))
    (v w : Model 4) :
    actualCoverCurvatureOperator (affinePullbackCoefficients B z L) x v w =
      actualCoverCurvatureOperator B (affineNativeMap z L x) (L v) (L w) := by
  rw [actualCoverCurvatureOperator_apply,actualCoverCurvatureOperator_apply,
    affinePullbackCoefficients_derivative B z L x hB v w,
    affinePullbackCoefficients_derivative B z L x hB w v]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.affinePullbackCoefficients_curvature
