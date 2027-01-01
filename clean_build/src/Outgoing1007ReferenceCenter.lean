import Outgoing1007JointGate
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1007
open GG02.G5R812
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
attribute [local reducible] axisBox fullDisk punctBox axisPlane
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open GC03
open SourceActualIncomingBallNative001
open GG02.Reentry994 GG02.Reentry992 GG02.Reentry993 GG02.Reentry983 GG02.Reentry990
open GG06.Rescue809 GG02.OriginalFrame809 GG02.OriginalBeta809 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open GG02.Reentry996 GG02.Reentry1002 GG02.Outgoing809 GG02.OriginalWeight809
open GG02.OutgoingFields809
theorem outgoing1007_normalized_axis_point (hn:0<n) (q:actual962FullPiece x d n) (u:E4)
 (hu:u∈(outgoing809NormalizedChart x d n S hn q).domain)
 (axis:(outgoing809NormalizedChart x d n S hn q).projection u∈
  SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion):
 let a:=actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
 let z:=(retained950NativeGauge a).symm u
 actual962Chart x d n hn q z∈range (capBranchInclusion x d n) :=by
 intro a z
 have hd:z∈(actual966ChartAt x d n S hn q).domain:=hu.1
 have hm:=(actual950_family_domain x d n S hn q z hd).2
 have ax:actual962SameX x d n S hn q z∈SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion:=by
  change (actual966ChartAt x d n S hn q).projection z∈_ at axis
  rwa [actual950_family_projection] at axis
 cases eq:actual962Chart x d n hn q z with
 | inr p=>exact ⟨p,rfl⟩
 | inl e=>
   have reg:actual962Chart x d n hn q z∈range (capCoverInclusion x d n):=⟨e,eq.symm⟩
   exact False.elim (((actual966_nondivisor_iff x d n S hn q z hm).mpr reg) ax)

theorem outgoing1007_reference_center (hn:0<n) (q:actual962FullPiece x d n)
 (axis:q.val∈range (capBranchInclusion x d n)):
 let D:=outgoing809SignData x d n S hn q
 actual962Chart x d n hn q D.center=q.val ∧
 D.center=(actual962Chart x d n hn q).symm q.val :=by
 intro D
 have hd:=actual950_family_domain x d n S hn q D.center D.mem
 have hit:=D.hit
 rw [actual950_family_projection] at hit
 have cap:actual962PiecePoint x d n q (actual962Chart x d n hn q D.center)=
   (⟨(capBranchedProjection x d n q.val).val,q.property⟩:capAttachmentBall x d):=
  (Geometry.GP942.Rescue809.outgoingInclusion_open x d S.completion).injective hit
 have proj:capBranchedProjection x d n q.val=
   capBranchedProjection x d n (actual962Chart x d n hn q D.center):=by
  apply Subtype.ext
  exact (congrArg Subtype.val cap).symm.trans (actual962_piece_point_val x d n q hd.2)
 have same:=actual976_outgoing_axis_equal x d n q.val (actual962Chart x d n hn q D.center) axis proj
 refine ⟨same,?_⟩
 have inv:=(actual962Chart x d n hn q).left_inv hd.1
 rw [same] at inv
 exact inv.symm
#print axioms outgoing1007_normalized_axis_point
#print axioms outgoing1007_reference_center
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1007
