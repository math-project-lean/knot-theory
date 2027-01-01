import OutgoingGlobalFilledFiniteDistance
import OriginalR013OutgoingFullOrbitAtSeam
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
def historicalOutgoingClosedWindow (beta gamma:ℝ) : Set ClosedBall4 :=
  outgoingAttachmentClosedPoint x d '' historicalOutgoingParameterWindow x d beta gamma

theorem historicalOutgoingClosedWindow_open (beta gamma:ℝ) : IsOpen (historicalOutgoingClosedWindow x d beta gamma) :=
  (outgoingAttachmentClosedPoint_isOpenEmbedding x d).isOpenMap _ (historicalOutgoingParameterWindow_open x d beta gamma)

theorem historicalOutgoingClosedWindow_puncture (beta gamma:ℝ) :
    actualOutgoingClosedBallPoint x d '' ((Subtype.val : outgoingComplementOpen x d→_) ⁻¹' historicalOutgoingParameterWindow x d beta gamma)=
      historicalOutgoingClosedWindow x d beta gamma ∩ capPuncturedBallOpen x d := by
  ext y
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u.val,hu,rfl⟩,u.property⟩
  · rintro ⟨⟨u,hu,rfl⟩,reg⟩
    exact ⟨⟨u,reg⟩,hu,rfl⟩
#print axioms historicalOutgoingClosedWindow_puncture
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
