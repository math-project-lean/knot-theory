import OpenCompletionMeasure
import PhysicalCompletedMeasure
import Attachment733RegularSupport
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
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
open SourceCapBranchedTopology
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledCompact SourceCapFilledHausdorff
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod SourceCapMetricBoundaryCoverage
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

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCornerChartMeasure SourceChartMetricDensity
open SourceActualCapEvenlyCovered
open SourceActualTwoCapDivisor001 SourceActualSeifertCap

local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open UniformSpace
theorem originalRegularComapCompletionProperty (mu:Measure (ActualTwoCapAttachment x d S.completion))
    (fin:IsFiniteMeasure mu) (muPos:Measure.IsOpenPosMeasure mu)
    (A:EMetricSpace (ActualTwoCapComplement x d S.completion))
    (ta:A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace (ActualTwoCapComplement x d S.completion))):
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    PhysicalCompletedMeasure A (attachment731RegularMeasure x d n S mu) := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI : IsFiniteMeasure mu := fin
  letI : Measure.IsOpenPosMeasure mu := muPos
  let rho:=attachment731RegularMeasure x d n S mu
  have pr:Measure.IsOpenPosMeasure rho:=attachment733_regular_open_support x d n S mu
  have fr:IsFiniteMeasure rho:=by
    constructor
    rw [show rho univ=mu ((Subtype.val : ActualTwoCapComplement x d S.completion→ ActualTwoCapAttachment x d S.completion) '' univ) from attachment731_regular_image_mass x d n S mu univ]
    exact measure_lt_top _ _
  letI : LocallyCompactSpace (ActualTwoCapComplement x d S.completion) := ChartedSpace.locallyCompactSpace (Model 4) _
  exact physicalCompletedMeasure_of_compatible A ta rho fr pr
#print axioms originalRegularComapCompletionProperty
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
