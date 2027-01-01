import P026RetainedCurvaturePieces
import P026CapCurvature

/-! Original P026 curvature material. Every retained value is built from
GG30's exact original reference coefficient. No solution, heat coefficient,
curvature tensor, covariance law, or fixedness assumption is an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261020
open NativeCoverCoefficientCurvature NativeCoverCartanCalculus NativeWeakCurvatureConstruction
open NativeCovariantCalculus
open P026Connection P026ArrowCurvature
open Geometry.GG32Original Geometry.GG32Metric Geometry.GG32Deck Geometry.GG33AxisAlgebra
universe u v

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)

open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG02.OriginalFrame809 Geometry.GG06.Rescue809
local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment
      x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def retained809Curvature (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) :=
  curvatureFromCoefficients (retained809Coefficients x d S hS p bp)

theorem retained809Curvature_smooth (hn : 0 < n) (beta : ℝ)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p) :
    ContDiffOn ℝ ∞ (retained809Curvature x d S hS p bp)
      (@Registry809.Native949ChartData.domain _ _
        (retained809NormalizedChart x d n S hn beta p bp)) :=
  curvatureFromCoefficients_smooth _ _
    (retained809NormalizedChart x d n S hn beta p bp).domain_open
    (retained809Coefficients_smooth x d S hS hn beta p bp)

theorem retained809Curvature_readback (hn : 0 < n) (beta : ℝ)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (z : Model 4) (hz : z ∈ (@Registry809.Native949ChartData.domain _ _
      (retained809NormalizedChart x d n S hn beta p bp))) (v w : Model 4) :
    retained809Curvature x d S hS p bp z ![v,w] =
      retainedCurvature x d S hS p
        ((retained950NativeGauge (retained984Weight x d n S p bp.val)).symm z)
        ![(retained950NativeGauge (retained984Weight x d n S p bp.val)).symm v,
          (retained950NativeGauge (retained984Weight x d n S p bp.val)).symm w] := by
  exact native_pullback_recovered_curvature _ _ z v w
    (((retainedCoefficients_smooth x d S hS p).contDiffAt
      ((S.atlas.charts p).uniformizing_open.mem_nhds hz.1.1)).differentiableAt (by simp))


#print axioms retained809Curvature_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
