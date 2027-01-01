import Repair809LocalityGate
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

open SourceCapFilledCompact SourceCapFilledHausdorff

theorem outgoing874_coordinate_range (hn:0<n) (r:capInteriorOpen x d n hn):
    range (outgoing870Coordinate x d n hn r)=(outgoing870InverseChartPartial x d n hn r).target :=by
  letI:=capFilledChartedSpace x d n hn
  let ip:=outgoing870InverseChartPartial x d n hn r
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    apply ip.map_source
    rw [outgoing870_inverse_chart_source]
    exact v.property
  · intro hz
    have hv:ip.symm z∈(outgoing870ChartPartial x d n hn r).target:=by
      rw [←outgoing870_inverse_chart_source]
      exact ip.map_target hz
    exact ⟨⟨ip.symm z,hv⟩,ip.right_inv hz⟩

theorem outgoing874_coordinate_open_range (hn:0<n) (r:capInteriorOpen x d n hn):
    IsOpen (range (outgoing870Coordinate x d n hn r)) :=by
  letI:=capFilledChartedSpace x d n hn
  rw [outgoing874_coordinate_range]
  exact (outgoing870InverseChartPartial x d n hn r).open_target

theorem outgoing874_same_L_chart_locality (hn:0<n) (k:Circle)
    (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ)
    (σ:Measure (CapFilledCarrier x d n)) (ν:Measure ClosedBall4)
    (W0:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V0:TopologicalSpace.Opens ClosedBall4)
    (phys:ActualOutgoingPhysicalTuple x d n S hn k g σ ν W0 V0)
    {a:axisPlane} {δ:ℝ} (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb:IsOpenEmbedding (fun z=>(L z).val.2)) (q:axisBox a δ):
    letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    let B:=range (fun z=>(L z).val.2)
    let r:=outgoing865SameInteriorLift x d n hn L q
    let j:=outgoing870Coordinate x d n hn r
    let U:=range j ∩ B
    IsOpen U ∧ (L q).val.2∈U ∧ U⊆B ∧
    ∃V:Set (CapFilledCarrier x d n),IsOpen V ∧ (L q).val.2∈V ∧ V⊆U ∧
    ∀a∈V,∀b∈V,
      ambientIntrinsic (𝓡∂4) g B a b=ambientIntrinsic (𝓡∂4) g U a b ∧
      ambientIntrinsic (𝓡∂4) g univ a b=ambientIntrinsic (𝓡∂4) g U a b :=by
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  intro B r j U
  have ou:IsOpen U:=(outgoing874_coordinate_open_range x d n hn r).inter emb.isOpen_range
  have pu:(L q).val.2∈U:=⟨⟨outgoing870CoordinateCenter x d n hn r,outgoing870_coordinate_center x d n hn r⟩,⟨q,rfl⟩⟩
  have sub:U⊆B:=inter_subset_right
  obtain ⟨V,ov,pv,vu,eq⟩:=outgoing874_actual_nearby_all_pairs x d n S hn k g σ ν W0 V0 phys (L q).val.2 U ou pu
  exact ⟨ou,pu,sub,V,ov,pv,vu,fun a ha b hb=>eq B sub a ha b hb⟩
#print axioms outgoing874_coordinate_open_range
#print axioms outgoing874_same_L_chart_locality
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
