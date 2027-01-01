import Center994Readback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry994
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
open SourceActualIncomingBallNative001
/-- Any supplied physical cap lift is the actual chosen axis lift, by original
singleton fibre, not by an assumed equality of chosen representatives. -/
theorem actual950_outgoing_center_matches (a:axisPlane) {δ:ℝ} (hd:0<δ)
 (L:axisBox a δ→ActualOutgoingFilledSeam x d n)
 (b:UnitS3 × capAttachmentTimeOpen x d)
 (param:(L (actual950AxisCenter a hd)).val.1=b)
 (axis:(L (actual950AxisCenter a hd)).val.2∈range (capBranchInclusion x d n))
 (w:CapFilledCarrier x d n)
 (cover:(capBranchedProjection x d n w).val=(capAttachmentCapPoint x d b).val):
 w=(L (actual950AxisCenter a hd)).val.2 :=by
 apply actual976_outgoing_axis_equal x d n _ w axis
 apply Subtype.ext
 have hp:=(L (actual950AxisCenter a hd)).property
 rw [param] at hp
 exact hp.trans cover.symm

theorem actual950_incoming_center_matches (a:axisPlane) {δ:ℝ} (hd:0<δ)
 (L:axisBox a δ→IncomingNativeFilledSeam x d n)
 (b:UnitS3 × capAttachmentTimeOpen x d)
 (param:(L (actual950AxisCenter a hd)).val.1=b)
 (axis:incoming773LiftPoint x d n (L (actual950AxisCenter a hd))∈incomingCapDivisor)
 (w:incomingCapBall)
 (cover:incomingNativeBallMap n w=incomingAttachmentCapPoint x d b):
 w=incoming773LiftPoint x d n (L (actual950AxisCenter a hd)) :=by
 apply actual976_incoming_axis_equal n _ w ((originalIncomingBall_axis_iff _).mp axis)
 rw [incoming773LiftPoint_projection,param]
 exact cover.symm
#print axioms actual950_outgoing_center_matches
#print axioms actual950_incoming_center_matches
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry994
