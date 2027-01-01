import FullTraceExactLocalMetric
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

theorem bothActualFilledShortPathLocalization (hS:S.GeometryConditions) (hn:0<n) (k:Circle):
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    ∀ (g:∀ _z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ] ℝ) (gamma:ℝ) (sigma:Measure (CapFilledCarrier x d n))
      (nu:Measure ClosedBall4) (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
      (gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion)),
      ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V → ActualSameCapMetricRestrictions x d n S hn g gamma gX →
      (∀ y:incomingCapBall, FilledPointShortPathLocalization x d n S gX (originalFilledIncomingAttachmentPoint x d S.completion y)) ∧
      (∀ y:capAttachmentBall x d, FilledPointShortPathLocalization x d n S gX (originalFilledOutgoingAttachmentPoint x d S.completion y)):=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  intro g gamma sigma nu W V gX phys res
  constructor
  · apply fullScalar_shortPathLocalization x d n S _ (filledIncomingAttachmentPoint_open x d S.completion).continuous gX
    intro y U ou yu
    obtain ⟨F,K,_,cf,hk,_,_,zero,_,out,sm,bd⟩:=incoming747_actual_global_neighborhood_sensor x d n S hS hn y U ou yu g gamma gX res
    exact ⟨F,K,cf,hk,zero,out,sm.of_le (by simp),bd⟩
  · apply fullScalar_shortPathLocalization x d n S _ (filledOutgoingAttachmentPoint_open x d S.completion).continuous gX
    intro y U ou yu
    obtain ⟨F,K,_,cf,hk,_,_,zero,_,out,sm,bd⟩:=outgoing762_actual_global_neighborhood_sensor x d n S hn k y U ou yu g gamma sigma nu W V gX phys res
    exact ⟨F,K,cf,hk,zero,out,sm.of_le (by simp),bd⟩
#print axioms bothActualFilledShortPathLocalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
