import Selected1001OriginalTupleV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1004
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
open GG02.Reentry996 GG02.Reentry993
open GG02.Reentry999 GG02.Reentry997
open GG02.Reentry995 GG02.G5R812
open GG02.Reentry1000
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry998
open GG02.NormalizedFamily809
theorem incoming1004_same_coordinate (hn:0<n) (a b:incomingCapBall) (v u:Model 4)
 (hv:v∈(incoming949Chart x d n S hn a).domain)
 (hu:u∈(incoming949Chart x d n S hn b).domain)
 (same:(incoming949Chart x d n S hn a).projection v=(incoming949Chart x d n S hn b).projection u)
 (axis:(incoming949Chart x d n S hn a).projection v∈SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion):v=u:=by
 let z:=incoming863InverseChart a v
 let w:=incoming863InverseChart b u
 have zv:z.val=v:=(incoming949_chart_exact a).2.2 v hv
 have wu:w.val=u:=(incoming949_chart_exact b).2.2 u hu
 have zv0:incomingNormalCoordinate z.val=0:=by
  rw [zv]
  exact (incomingNormalCoordinate_zero_iff v).mpr ((incoming949_original_axis x d n S hn a v hv).mp axis)
 have cov:incomingNativeBallMap n z=incomingNativeBallMap n w:=
  (Geometry.GP942.Rescue809.incomingInclusion_open x d S.completion).injective same
 have eq:=actual976_incoming_axis_equal n z w zv0 cov
 exact zv.symm.trans ((congrArg Subtype.val eq).symm.trans wu)

theorem incoming1004_projection_agrees (hn:0<n) (a b:incomingCapBall) (z:Model 4)
 (ha:z∈(incoming949Chart x d n S hn a).domain)
 (hb:z∈(incoming949Chart x d n S hn b).domain):
 (incoming949Chart x d n S hn b).projection z=(incoming949Chart x d n S hn a).projection z:=by
 have same:incoming863InverseChart b z=incoming863InverseChart a z:=by
  apply Subtype.ext
  exact ((incoming949_chart_exact b).2.2 z hb).trans ((incoming949_chart_exact a).2.2 z ha).symm
 change Geometry.GP942.Rescue809.incomingInclusion x d S.completion
  (incomingNativeBallMap n (incoming863InverseChart b z))=_
 rw [same]
 rfl
#print axioms incoming1004_same_coordinate
#print axioms incoming1004_projection_agrees
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1004
