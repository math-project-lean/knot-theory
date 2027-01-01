import Retained996ReadbackV3
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry996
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
/-- An actual normalized retained chart and actual incoming record, at arbitrary equal
physical axis lifts, supply the SAME provided D5 window with its true beta-safe parameter. -/
theorem incoming996_actual_window (hn:0<n)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ) (β:ℝ)
 (D5:GG05Data x d n S hn g β) (p:Completion.Surface d.disk)
 (bp:retained949Domain x d n S p) (center:incomingCapBall) (v u:Model 4)
 (hv:v∈(retained809NormalizedChart x d n S hn β p bp).domain)
 (hu:u∈(incoming949Chart x d n S hn center).domain)
 (same:(retained809NormalizedChart x d n S hn β p bp).projection v=
  (incoming949Chart x d n S hn center).projection u)
 (axis:(retained809NormalizedChart x d n S hn β p bp).projection v∈
  SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion):
 ∃a:axisPlane,
 a.val=(retained950NativeGauge (retained984Weight x d n S p bp.val)).symm v ∧
 a.val∈uniformizingSource S.completion n (S.atlas.charts p).chart ∧
 ∃b:UnitS3 × capAttachmentTimeOpen x d,
 b.2.val<β ∧ (S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b ∧
 Incoming933SignedNativeWindow x d n S hn β p a ∧
 incomingNativeBallMap n (incoming863InverseChart center u)=incomingAttachmentCapPoint x d b ∧
 (incoming863InverseChart center u).val=u ∧
 retained950NativeGauge (retained984Weight x d n S p bp.val)=
  retained950NativeGauge (retained984Weight x d n S p a.val) :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let z:=(retained950NativeGauge (retained984Weight x d n S p bp.val)).symm v
 obtain ⟨hz,hp,inside,gauge⟩:=retained996_readback x d n S hn β p bp v hv
 have ax:z 2=0 ∧ z 3=0:=(retained996_axis x d n S hn β p bp v hv).mp axis
 have az:z∈axisPlane:=by
  change normalProjection z=0
  exact (GG13.normalProjection_eq_zero_iff z).mpr ax
 let a:axisPlane:=⟨z,az⟩
 let w:=incoming863InverseChart center u
 let c:=incomingNativeBallMap n w
 have cs:Geometry.GP942.Rescue809.incomingInclusion x d S.completion c=
  rightInclusion (actualTwoCapOverlap x d S.completion)
   (⟨uniformizingMap S.completion n (S.atlas.charts p).chart a.val,hz.2⟩:
     capAttachmentOriginalPiece x d S.completion):=same.symm.trans hp
 obtain ⟨b,hc,hr,below⟩:=G5R812.actual950_incoming_cross_below_beta x d S.completion β c
  ⟨uniformizingMap S.completion n (S.atlas.charts p).chart a.val,hz.2⟩ inside cs
 have ha:a.val∈(S.atlas.charts p).chart.chart.source:=by
  have h:normalUniformizingCoordinates n a.val∈(S.atlas.charts p).chart.chart.source:=hz.1
  rwa [actual950_normal_coordinates_axis n a.val a.property] at h
 have point:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b:=by
  have h:=congrArg Subtype.val hr
  change (S.atlas.charts p).chart.chart (normalUniformizingCoordinates n a.val)=_ at h
  rw [actual950_normal_coordinates_axis n a.val a.property] at h
  exact h
 refine ⟨a,rfl,hz.1,b,below,point,D5.incoming p a ha b point below,hc,?_,gauge⟩
 exact (incoming949_chart_exact center).2.2 u hu
#print axioms incoming996_actual_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry996
