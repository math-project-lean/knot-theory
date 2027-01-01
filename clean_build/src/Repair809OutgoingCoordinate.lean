import Repair809OutgoingInverse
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

def outgoing870CoordinateDomain (hn:0<n) (r:capInteriorOpen x d n hn):TopologicalSpace.Opens E4 :=by
  letI:=capInteriorEuclideanChartedSpace x d n hn
  exact ⟨(outgoing870ChartPartial x d n hn r).target,(outgoing870ChartPartial x d n hn r).open_target⟩

def outgoing870CoordinateCenter (hn:0<n) (r:capInteriorOpen x d n hn):outgoing870CoordinateDomain x d n hn r :=by
  letI:=capInteriorEuclideanChartedSpace x d n hn
  exact ⟨outgoing870ChartPartial x d n hn r r,
    (outgoing870ChartPartial x d n hn r).map_source (mem_extChartAt_source r)⟩

def outgoing870Coordinate (hn:0<n) (r:capInteriorOpen x d n hn):
    outgoing870CoordinateDomain x d n hn r→CapFilledCarrier x d n :=
  fun v=>outgoing870InverseChartPartial x d n hn r v.val

theorem outgoing870_coordinate_center (hn:0<n) (r:capInteriorOpen x d n hn):
    outgoing870Coordinate x d n hn r (outgoing870CoordinateCenter x d n hn r)=r.val :=by
  letI:=capInteriorEuclideanChartedSpace x d n hn
  exact congrArg Subtype.val ((outgoing870ChartPartial x d n hn r).left_inv (mem_extChartAt_source r))

theorem outgoing870_coordinate_derivative (hn:0<n) (r:capInteriorOpen x d n hn):
    letI:=capFilledChartedSpace x d n hn
    ∀v:outgoing870CoordinateDomain x d n hn r,
      Injective (mfderiv 𝓘(ℝ,E4) (𝓡∂4) (outgoing870Coordinate x d n hn r) v) :=by
  letI:=capFilledChartedSpace x d n hn
  let V:=outgoing870CoordinateDomain x d n hn r
  let c:=outgoing870CoordinateCenter x d n hn r
  let ip:=outgoing870InverseChartPartial x d n hn r
  let vp:=openInclusionPartialDiffeomorph 𝓘(ℝ,E4) V c
  intro v
  have hv:v∈(vp.trans ip).source:=by
    refine ⟨mem_univ _,?_⟩
    change v.val∈(outgoing870InverseChartPartial x d n hn r).source
    rw [outgoing870_inverse_chart_source]
    exact v.property
  exact repaired809_partial_derivative_injective 𝓘(ℝ,E4) (𝓡∂4) (vp.trans ip) v hv

theorem outgoing870_coordinate_smooth (hn:0<n) (r:capInteriorOpen x d n hn):
    letI:=capFilledChartedSpace x d n hn
    ContMDiff 𝓘(ℝ,E4) (𝓡∂4) ∞ (outgoing870Coordinate x d n hn r) :=by
  letI:=capFilledChartedSpace x d n hn
  let ip:=outgoing870InverseChartPartial x d n hn r
  intro v
  have hv:v.val∈ip.source:=by rw [outgoing870_inverse_chart_source];exact v.property
  exact ((ip.contMDiffOn_toFun v.val hv).contMDiffAt (ip.open_source.mem_nhds hv)).comp v contMDiff_subtype_val.contMDiffAt
#print axioms outgoing870_coordinate_derivative
#print axioms outgoing870_coordinate_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
