import Repair809OutgoingCoordinate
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

open SourceSmoothTensorPullback

def outgoing870CoordinateTensor (hn:0<n)
    (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ) (r:capInteriorOpen x d n hn):
    letI:=capFilledChartedSpace x d n hn
    ∀v:outgoing870CoordinateDomain x d n hn r,TangentSpace 𝓘(ℝ,E4) v→L[ℝ] TangentSpace 𝓘(ℝ,E4) v→L[ℝ]ℝ :=by
  letI:=capFilledChartedSpace x d n hn
  exact smoothTensorPullback 𝓘(ℝ,E4) (𝓡∂4) (outgoing870Coordinate x d n hn r) g

def Outgoing870CoordinateMetric (hn:0<n)
    (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ) (r:capInteriorOpen x d n hn):Prop :=
    let G:=outgoing870CoordinateTensor x d n hn g r
    ContMDiff (𝓘(ℝ,E4)).tangent 𝓘(ℝ,ℝ) ∞
      (fun v:TangentBundle 𝓘(ℝ,E4) (outgoing870CoordinateDomain x d n hn r)=>G v.proj v.2 v.2) ∧
    (∀v:outgoing870CoordinateDomain x d n hn r,∀u:TangentSpace 𝓘(ℝ,E4) v,u≠0→0<G v u u) ∧
    (∀v:outgoing870CoordinateDomain x d n hn r,∀u w:TangentSpace 𝓘(ℝ,E4) v,G v u w=G v w u)

theorem outgoing870_coordinate_metric (hn:0<n) (k:Circle)
    (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ)
    (σ:Measure (CapFilledCarrier x d n)) (ν:Measure ClosedBall4)
    (W0:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V0:TopologicalSpace.Opens ClosedBall4)
    (phys:ActualOutgoingPhysicalTuple x d n S hn k g σ ν W0 V0)
    (r:capInteriorOpen x d n hn):Outgoing870CoordinateMetric x d n hn g r :=by
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  refine ⟨?_,?_,?_⟩
  · exact smoothTensorPullback_quadratic_smooth 𝓘(ℝ,E4) (𝓡∂4)
      (outgoing870Coordinate x d n hn r) (outgoing870_coordinate_smooth x d n hn r) g phys.2.2.1
  · intro v u hu
    apply phys.2.1 (outgoing870Coordinate x d n hn r v)
    intro hz
    apply hu
    exact (outgoing870_coordinate_derivative x d n hn r v) (hz.trans (map_zero _).symm)
  · intro v u w
    exact phys.1 _ _ _

theorem outgoing870_same_L_metric (hn:0<n) (k:Circle)
    (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ)
    (σ:Measure (CapFilledCarrier x d n)) (ν:Measure ClosedBall4)
    (W0:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V0:TopologicalSpace.Opens ClosedBall4)
    (phys:ActualOutgoingPhysicalTuple x d n S hn k g σ ν W0 V0)
    {a:axisPlane} {δ:ℝ} (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n)) (q:axisBox a δ):
    let r:=outgoing865SameInteriorLift x d n hn L q
    Outgoing870CoordinateMetric x d n hn g r ∧
    outgoing870Coordinate x d n hn r (outgoing870CoordinateCenter x d n hn r)=(L q).val.2 :=by
  intro r
  exact ⟨outgoing870_coordinate_metric x d n S hn k g σ ν W0 V0 phys r,outgoing870_coordinate_center x d n hn r⟩
#print axioms outgoing870_coordinate_metric
#print axioms outgoing870_same_L_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
