import Outgoing994CenteredPacket
import Axis994LiftMatchesV2
import Outgoing993NormalizedProjectionV3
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
open GG02.Reentry994 GG02.Reentry992 GG02.Reentry993 GG02.Reentry983 GG02.Reentry990
theorem outgoing995_aligned_positive (hn:0<n) (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ) (β:ℝ)
 (p:Completion.Surface d.disk) (a:axisPlane) (b:UnitS3 × capAttachmentTimeOpen x d)
 (point:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true b)
 (src:a.val∈uniformizingSource S.completion n (S.atlas.charts p).chart)
 (window:Outgoing933SignedNativeWindow x d n S hn g β p a)
 (w:CapFilledCarrier x d n) (cover:(capBranchedProjection x d n w).val=(capAttachmentCapPoint x d b).val):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 letI:=capFilledChartedSpace x d n hn
 letI:=capFilledIsManifold x d n hn
 ∃δ:ℝ,∃hd:0<δ,∃L:C(axisBox a δ,ActualOutgoingFilledSeam x d n),
 ∃emb:IsOpenEmbedding (fun q=>(L q).val.2),
 (L (actual950AxisCenter a hd)).val.1=b ∧
 w=(L (actual950AxisCenter a hd)).val.2 ∧
 (∀q,originalCollarAmbient x d S.completion true (L q).val.1=
  uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
 let q₀:=actual950AxisCenter a hd
 let es:=GG02.original891SourceFrame
 let et:=GG02.original891TargetFrame
 let P:=outgoing884Pair x d n hn a δ L emb q₀ es et
 let r:=outgoing865SameInteriorLift x d n hn L q₀
 let j:=outgoing877CoordinateChart x d n hn r et
 let c:=es.symm a.val
 let ws:=normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart (normalUniformizingCoordinates n (es c))
 let wt:= -(Native911.sc02ChartSign x d n hn r (et (P c)))
 ∃(V:Set (Coord 4)) (oV:IsOpen V),c∈V ∧ V⊆P.source ∧
 (∀u∈V,es u∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
 let Q:=coordinate990Partial P ws wt V oV
 (axis953Frame ws c∈Q.source ∧ Q (axis953Frame ws c)=axis953Frame wt (P c) ∧
 ContDiffOn ℝ ∞ Q Q.source ∧ ContDiffOn ℝ ∞ Q.symm Q.target ∧
 (∀u∈Q.source,0<(fderiv ℝ Q u).det) ∧ (∀v∈Q.target,0<(fderiv ℝ Q.symm v).det)) ∧
 ∀v∈Q.source,∃hu:es ((axis953Frame ws).symm v)∈GG06.Rescue809.retained949Domain x d n S p,
 ∃c':capAttachmentBall x d,
 (capBranchedProjection x d n (j ((axis953Frame wt).symm (Q v)))).val=c'.val ∧
 GG06.Rescue809.retained949Map x d n S p ⟨es ((axis953Frame ws).symm v),hu⟩=
 Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c' :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 obtain ⟨δ,hd,L,emb,param,axis,post,A,oA,cA,sub,fw,bw,_pf,_pb,_slots,sign⟩ :=
  actual950_outgoing_centered_packet x d n S hn β g p a b point window
 have matched:=actual950_outgoing_center_matches x d n a hd L b param axis w cover
 let q₀:=actual950AxisCenter a hd
 let es:=GG02.original891SourceFrame
 let et:=GG02.original891TargetFrame
 let P:=outgoing884Pair x d n hn a δ L emb q₀ es et
 let r:=outgoing865SameInteriorLift x d n hn L q₀
 let j:=outgoing877CoordinateChart x d n hn r et
 let c:=es.symm a.val
 let ws:=normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart (normalUniformizingCoordinates n (es c))
 let wt:= -(Native911.sc02ChartSign x d n hn r (et (P c)))
 let B:=A∩es ⁻¹' uniformizingSource S.completion n (S.atlas.charts p).chart
 have oB:IsOpen B:=oA.inter ((uniformizingSource_isOpen S.completion n (S.atlas.charts p).chart).preimage es.continuous)
 have cB:c∈B:=by
  refine ⟨cA,?_⟩
  change es (es.symm a.val)∈uniformizingSource S.completion n (S.atlas.charts p).chart
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact src
 have sb:B⊆P.source:=fun _ h=>sub h.1
 have cal:0<wt*(fderiv ℝ P c).det/ws:=sign c cA
 obtain ⟨V,oV,cV,sV,pos⟩:=positive992_partial P B oB c cB sb
  (fw.mono inter_subset_left) (bw.mono (image_mono inter_subset_left)) ws wt cal
 have safe:∀u∈V,es u∈uniformizingSource S.completion n (S.atlas.charts p).chart:=fun _ h=>(sV h).2
 refine ⟨δ,hd,L,emb,param,matched,post,V,oV,cV,fun _ h=>sb (sV h),safe,pos,?_⟩
 exact outgoing993_normalized_projection x d n S hn p a δ L emb post q₀ ws wt V oV safe
#print axioms outgoing995_aligned_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry995
