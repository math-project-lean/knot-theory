import P012IncomingPhysicalPoint

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 200000
set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function Manifold
open scoped ContDiff Manifold Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCollarIdentification
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachmentSmooth001 SourceActualTwoCapAdjointParallelGauge
open SourceActualIncomingRadialProjection001 SourceActualIncomingBoundaryNative001 SourceActualIncomingBallNative001 SourceActualTwoCapComplement
open SourceActualIncomingNativeBoundaryLift001 SourceActualIncomingCapAdjoint001 SourceActualIncomingBoundaryGauge001
open SourceActualIncomingPhysicalSeam001 SourceActualTwoCapEndFrame
open SourceActualTwoCapEndFrameDeck SourceActualTwoCapEndFrameSmooth SourceActualTwoCapFrameConnection
open SourceActualIncomingNativeDeckIsotropy001 SourceActualIncomingNativeDeck001
open ASDNormalConventions
open KnotHolonomy.Analysis.SU2AngularConnection

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (theta : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (hAb : AbelianBoundary S)

open Geometry.GG14 Geometry.GG16

/-- The original physical chart reads the actual native regular fibre through
its literal retained-point equality. This bridge is independent of any
selected frame record, so its aliases are checked once at the native point. -/
theorem p012IncomingPhysicalChartReadback (s : Completion.Surface d.disk)
    (z : IncomingNativeFilledSeam x d n) (hz : z.val.2 ≠ 0)
    (q : ActualOriginalOffAxis S.bundle (S.atlas.charts s))
    (he : p012IncomingPhysicalPoint x d S z hz =
      coverPoint n (S.atlas.charts s).chart q) (A : AdjointModel) :
    actualEndToOriginalModelField S.bundle (S.atlas.charts s) false q.val
      (Geometry.P012IncomingFrame.frameOperator x d S hS theta hR hAb
        (p012IncomingRegularParameter x d n z hz) A) =
    (S.atlas.charts s).fiberIsometry q
      (Eq.ndrec (motive := fun p => Fiber S.bundle p)
        (p012IncomingPhysicalFrame x d S hS theta hR hAb z hz A) he) := by
  exact Geometry.P012IncomingFrame.original_chart_readback x d S hS theta hR hAb s
    (p012IncomingRegularParameter x d n z hz) q he A

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.p012IncomingPhysicalChartReadback
