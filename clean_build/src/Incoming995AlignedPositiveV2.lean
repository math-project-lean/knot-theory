import Incoming994CenteredPacket
import Axis994LiftMatchesV2
import Incoming993NormalizedProjectionV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry995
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
/-- One actual original window supplies the aligned centre, positive two-sided smooth map,
and literal projection equality. Independent existential windows are never identified. -/
theorem incoming995_aligned_positive (hn:0<n) (β:ℝ)
 (p:Completion.Surface d.disk) (a:axisPlane) (b:UnitS3 × capAttachmentTimeOpen x d)
 (point:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b)
 (src:a.val∈uniformizingSource S.completion n (S.atlas.charts p).chart)
 (window:Incoming933SignedNativeWindow x d n S hn β p a)
 (w:incomingCapBall) (cover:incomingNativeBallMap n w=incomingAttachmentCapPoint x d b):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 ∃δ:ℝ,∃hd:0<δ,∃L:C(axisBox a δ,IncomingNativeFilledSeam x d n),
 ∃emb:IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)),
 (L (actual950AxisCenter a hd)).val.1=b ∧
 w=incoming773LiftPoint x d n (L (actual950AxisCenter a hd)) ∧
 (∀q,originalCollarAmbient x d S.completion false (L q).val.1=
  uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
 let q₀:=actual950AxisCenter a hd
 let es:=GG02.original891SourceFrame
 let et:=GG02.original891TargetFrame
 let s:=fun q:axisBox a δ=>es.symm (originalBoxPos q)
 let hs:=es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
 let t:=fun q=>incoming773LiftPoint x d n (L q)
 let j:=incoming872CoordinateChart (t q₀) et
 let P:=coordinate880Partial q₀ s hs t emb j
 let c:=es.symm a.val
 let ws:=normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart (normalUniformizingCoordinates n (es c))
 ∃(V:Set (Coord 4)) (oV:IsOpen V),c∈V ∧ V⊆P.source ∧
 (∀u∈V,es u∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
 let Q:=coordinate990Partial P ws 1 V oV
 (axis953Frame ws c∈Q.source ∧ Q (axis953Frame ws c)=axis953Frame 1 (P c) ∧
 ContDiffOn ℝ ∞ Q Q.source ∧ ContDiffOn ℝ ∞ Q.symm Q.target ∧
 (∀u∈Q.source,0<(fderiv ℝ Q u).det) ∧ (∀v∈Q.target,0<(fderiv ℝ Q.symm v).det)) ∧
 ∀v∈Q.source,∃hu:es ((axis953Frame ws).symm v)∈GG06.Rescue809.retained949Domain x d n S p,
 GG06.Rescue809.retained949Map x d n S p ⟨es ((axis953Frame ws).symm v),hu⟩=
 Geometry.GP942.Rescue809.incomingInclusion x d S.completion
  (incomingNativeBallMap n (j ((axis953Frame 1).symm (Q v)))) :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 obtain ⟨δ,hd,L,emb,param,axis,post,A,oA,cA,sub,fw,bw,_pf,_pb,_slots,oB,cB,sign⟩ :=
  actual950_incoming_centered_packet x d n S hn β p a b point src window
 have matched:=actual950_incoming_center_matches x d n a hd L b param axis w cover
 let q₀:=actual950AxisCenter a hd
 let es:=GG02.original891SourceFrame
 let et:=GG02.original891TargetFrame
 let s:=fun q:axisBox a δ=>es.symm (originalBoxPos q)
 let hs:=es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
 let t:=fun q=>incoming773LiftPoint x d n (L q)
 let j:=incoming872CoordinateChart (t q₀) et
 let P:=coordinate880Partial q₀ s hs t emb j
 let c:=es.symm a.val
 let ws:=normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart (normalUniformizingCoordinates n (es c))
 let B:=A∩es ⁻¹' uniformizingSource S.completion n (S.atlas.charts p).chart
 have sb:B⊆P.source:=fun _ h=>sub h.1
 have cal:0<1*(fderiv ℝ P c).det/ws:=sign c cB
 obtain ⟨V,oV,cV,sV,pos⟩:=positive992_partial P B oB c cB sb
  (fw.mono inter_subset_left) (bw.mono (image_mono inter_subset_left)) ws 1 cal
 have safe:∀u∈V,es u∈uniformizingSource S.completion n (S.atlas.charts p).chart:=fun _ h=>(sV h).2
 refine ⟨δ,hd,L,emb,param,matched,post,V,oV,cV,fun _ h=>sb (sV h),safe,pos,?_⟩
 exact incoming993_normalized_projection x d n S p a δ L emb post q₀ ws 1 V oV safe
#print axioms incoming995_aligned_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry995
