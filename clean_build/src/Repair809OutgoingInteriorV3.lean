import Outgoing865ActualInteriorV2
import Repair809PartialDerivative
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.ActualOutgoingFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

def outgoing870InteriorPartial (hn:0<n) (r:capInteriorOpen x d n hn):
    letI:=capFilledChartedSpace x d n hn
    letI:=capInteriorEuclideanChartedSpace x d n hn
    PartialDiffeomorph 𝓘(ℝ,E4) (𝓡∂4) (capInteriorOpen x d n hn) (CapFilledCarrier x d n) ∞ :=by
  letI:=capFilledChartedSpace x d n hn
  letI:=capInteriorEuclideanChartedSpace x d n hn
  exact (capInteriorModelDiffeomorph x d n hn).toPartialDiffeomorph.trans
    (openInclusionPartialDiffeomorph (𝓡∂4) (capInteriorOpen x d n hn) r)

theorem outgoing870_interior_partial_source (hn:0<n) (r:capInteriorOpen x d n hn):
    (outgoing870InteriorPartial x d n hn r).source=univ :=by
  ext q
  change (q∈(univ:Set (capInteriorOpen x d n hn)) ∧ q∈(univ:Set (capInteriorOpen x d n hn))) ↔ q∈univ
  simp

theorem outgoing870_interior_partial_value (hn:0<n) (r q:capInteriorOpen x d n hn):
    outgoing870InteriorPartial x d n hn r q=q.val :=rfl

theorem outgoing870_interior_derivative_injective (hn:0<n) (r q:capInteriorOpen x d n hn):
    letI:=capFilledChartedSpace x d n hn
    letI:=capInteriorEuclideanChartedSpace x d n hn
    Injective (mfderiv 𝓘(ℝ,E4) (𝓡∂4)
      (Subtype.val:capInteriorOpen x d n hn→CapFilledCarrier x d n) q) :=by
  letI:=capFilledChartedSpace x d n hn
  letI:=capInteriorEuclideanChartedSpace x d n hn
  have h:q∈(outgoing870InteriorPartial x d n hn r).source:=by
    rw [outgoing870_interior_partial_source]
    trivial
  exact repaired809_partial_derivative_injective 𝓘(ℝ,E4) (𝓡∂4) (outgoing870InteriorPartial x d n hn r) q h
#print axioms outgoing870_interior_derivative_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
