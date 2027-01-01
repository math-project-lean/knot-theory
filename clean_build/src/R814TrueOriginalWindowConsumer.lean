import G5R812Actual950AxisCoordinatesV2
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG05
import R814Primitive
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Original814
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
/-- A beta-safe *actual* outgoing/retained axis pair supplies the original GG05
window arguments; the collar parameter is not postulated or independently reselected. -/
theorem actual814_outgoing_axis_registered (hS:S.GeometryConditions) (hn:0<n) (k:Circle) (β:ℝ)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ) (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
 (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
 (phys:ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V) (D3:GG03Data x d n S hn g β)
 (p:Completion.Surface d.disk) (a:axisPlane)
 (src:a.val∈uniformizingSource S.completion n (S.atlas.charts p).chart)
 (ret:uniformizingMap S.completion n (S.atlas.charts p).chart a.val∈capAttachmentOriginalPiece x d S.completion)
 (c:capAttachmentBall x d)
 (inside:rightInclusion (actualTwoCapOverlap x d S.completion) ⟨_,ret⟩∈actual950RetainedBetaImage x d S.completion β)
 (same:Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c=
  rightInclusion (actualTwoCapOverlap x d S.completion) ⟨_,ret⟩):
 ∃b:UnitS3 × capAttachmentTimeOpen x d,
 c=capAttachmentCapPoint x d b ∧ b.2.val<β ∧
 (S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true b ∧
 Outgoing933SignedNativeWindow x d n S hn g β p a :=by
 have D5:=GG05Data.ofRegistered x d n S hS hn k g sigma nu W V β phys D3
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 have ha:a.val∈(S.atlas.charts p).chart.chart.source:=by
  have h:normalUniformizingCoordinates n a.val∈(S.atlas.charts p).chart.chart.source:=src
  rwa [actual950_normal_coordinates_axis n a.val a.property] at h
 obtain ⟨b,hc,hr,below⟩:=actual950_outgoing_cross_below_beta x d S.completion β c ⟨_,ret⟩ inside same
 have point:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true b:=by
  have hp:=congrArg Subtype.val hr
  change uniformizingMap S.completion n (S.atlas.charts p).chart a.val=(capAttachmentOriginalPoint x d S.completion b).val at hp
  change (S.atlas.charts p).chart.chart (normalUniformizingCoordinates n a.val)=_ at hp
  rw [actual950_normal_coordinates_axis n a.val a.property] at hp
  exact hp
 exact ⟨b,hc,below,point,D5.outgoing p a ha b point below⟩

theorem actual814_incoming_axis_registered (hS:S.GeometryConditions) (hn:0<n) (k:Circle) (β:ℝ)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ) (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
 (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
 (phys:ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V) (D3:GG03Data x d n S hn g β)
 (p:Completion.Surface d.disk) (a:axisPlane)
 (src:a.val∈uniformizingSource S.completion n (S.atlas.charts p).chart)
 (ret:uniformizingMap S.completion n (S.atlas.charts p).chart a.val∈capAttachmentOriginalPiece x d S.completion)
 (c:incomingCapBall)
 (inside:rightInclusion (actualTwoCapOverlap x d S.completion) ⟨_,ret⟩∈actual950RetainedBetaImage x d S.completion β)
 (same:Geometry.GP942.Rescue809.incomingInclusion x d S.completion c=
  rightInclusion (actualTwoCapOverlap x d S.completion) ⟨_,ret⟩):
 ∃b:UnitS3 × capAttachmentTimeOpen x d,
 c=incomingAttachmentCapPoint x d b ∧ b.2.val<β ∧
 (S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b ∧
 Incoming933SignedNativeWindow x d n S hn β p a :=by
 have D5:=GG05Data.ofRegistered x d n S hS hn k g sigma nu W V β phys D3
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 have ha:a.val∈(S.atlas.charts p).chart.chart.source:=by
  have h:normalUniformizingCoordinates n a.val∈(S.atlas.charts p).chart.chart.source:=src
  rwa [actual950_normal_coordinates_axis n a.val a.property] at h
 obtain ⟨b,hc,hr,below⟩:=actual950_incoming_cross_below_beta x d S.completion β c ⟨_,ret⟩ inside same
 have point:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b:=by
  have hp:=congrArg Subtype.val hr
  change uniformizingMap S.completion n (S.atlas.charts p).chart a.val=(incomingAttachmentOriginalPoint x d S.completion b).val at hp
  change (S.atlas.charts p).chart.chart (normalUniformizingCoordinates n a.val)=_ at hp
  rw [actual950_normal_coordinates_axis n a.val a.property] at hp
  exact hp
 exact ⟨b,hc,below,point,D5.incoming p a ha b point below⟩
#print axioms actual814_outgoing_axis_registered
#print axioms actual814_incoming_axis_registered
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Original814
