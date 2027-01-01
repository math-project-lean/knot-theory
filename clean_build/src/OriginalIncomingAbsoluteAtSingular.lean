import OriginalOutgoingFullRelativeOrbit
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
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001

open SourceActualSeifertCap SourceCapPuncturedProjection
def IncomingGlobalCapMetricAt (hn:0<n):
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion) → incomingCapBall → Prop:=
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  fun gX y=>∃B:Set incomingCapBall,IsOpen B ∧ y∈B ∧ ∀u v:incomingComplementOpen,u.val∈B → v.val∈B →
    ambientIntrinsic (𝓡 4) gX.tensor univ (incomingComplementInclusion x d S.completion u) (incomingComplementInclusion x d S.completion v)=
      ambientIntrinsic (𝓡 4) (incomingDownstairsTensor x d S hn) univ u v

theorem originalIncomingTrueGlobalCapMetricAt (hn:0<n) (y:incomingCapBall):
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  ∀ gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),IncomingFilledPairwiseCapMetric x d n S hn gX y →
    IncomingGlobalCapMetricAt x d n S hn gX y:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  intro gX hyp
  obtain ⟨B,oB,yB,_,eq⟩:=hyp univ isOpen_univ (mem_univ y)
  exact ⟨B,oB,yB,fun a b ha hb=>by simpa only [preimage_univ] using eq a b ha hb⟩
#print axioms originalIncomingTrueGlobalCapMetricAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
