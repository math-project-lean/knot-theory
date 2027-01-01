import OriginalFilledSeamDownstairsDiameter
import OriginalFilledCollarExistsRegularSequence
import FilterDiameterCompletion
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
theorem originalAttachmentPhysicalEMetric :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
    ∃ A:EMetricSpace (ActualTwoCapComplement x d S.completion),
      A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace (ActualTwoCapComplement x d S.completion)) ∧
      ∀ a b,A.edist a b=ambientIntrinsic (𝓡 4) gX.tensor univ a b := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let : LocallyCompactSpace (ActualTwoCapComplement x d S.completion) := ChartedSpace.locallyCompactSpace (Model 4) _
  intro gX
  have cg:=(SourceSmoothMetricQuadratic.smoothMetricQuadratic_contMDiff gX).continuous
  exact ⟨locallyCompactPhysicalEMetric (𝓡 4) gX.tensor gX.positive cg,
    locallyCompactPhysicalTopologyEq (𝓡 4) gX.tensor gX.positive cg,fun _ _=>rfl⟩
#print axioms originalAttachmentPhysicalEMetric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
